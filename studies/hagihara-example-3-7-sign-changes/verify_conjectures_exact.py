#!/usr/bin/python3
# -*- coding: ascii -*-
"""Trusted verifier for the Hagihara Example 3.7 certificate (issue #3904).

Pure standard library: json, sys, os, re, ast, fractions.  No floating point,
no true-division operator, no assert statements (self-audited below).

Usage:  /usr/bin/python3 -I -B verify_conjectures_exact.py [cert.json]
Exit codes: 0 = ACCEPT, 1 = REJECT, 3 = internal crash (should never happen).
"""
import ast
import json
import os
import re
import sys
from fractions import Fraction

sys.set_int_max_str_digits(20000)

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_CERT = os.path.join(HERE, "cert", "hagihara_certificate.json")

ALLOWED_IMPORTS = {"ast", "json", "os", "re", "sys", "fractions", "hashlib", "pathlib"}
VARS = ("n", "t", "y", "z", "w", "lam")
VIDX = {v: i for i, v in enumerate(VARS)}
NV = len(VARS)


class Reject(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise Reject(msg)


# ---------------------------------------------------------------- self audit
def self_audit(path, extra=()):
    allowed = set(ALLOWED_IMPORTS) | set(extra)
    with open(path, "r", encoding="ascii") as fh:
        src = fh.read()
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            raise Reject("self-audit: float/complex literal at line %d" % node.lineno)
        if isinstance(node, ast.Name) and node.id in ("float", "complex", "eval", "exec", "compile", "__import__"):
            raise Reject("self-audit: forbidden name %s at line %d" % (node.id, node.lineno))
        if isinstance(node, ast.Attribute) and node.attr in ("float", "__truediv__"):
            raise Reject("self-audit: forbidden attribute at line %d" % node.lineno)
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise Reject("self-audit: '/' operator at line %d" % node.lineno)
        if isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            raise Reject("self-audit: '/=' operator at line %d" % node.lineno)
        if isinstance(node, ast.Assert):
            raise Reject("self-audit: assert statement at line %d" % node.lineno)
        if isinstance(node, ast.Import):
            for a in node.names:
                if a.name.split(".")[0] not in allowed:
                    raise Reject("self-audit: import %s" % a.name)
        if isinstance(node, ast.ImportFrom):
            if node.level or (node.module or "").split(".")[0] not in allowed:
                raise Reject("self-audit: import from %s" % node.module)
    return True


# ---------------------------------------------------------------- strict JSON
RE_INT = re.compile(r"\A-?(0|[1-9][0-9]*)\Z")
RE_RAT = re.compile(r"\A-?(0|[1-9][0-9]*)/([1-9][0-9]*)\Z")


def _no_float(s):
    raise Reject("float literal in JSON: %r" % s)


def _no_const(s):
    raise Reject("non-finite constant in JSON: %r" % s)


def _pairs(pairs):
    d = {}
    for k, v in pairs:
        if k in d:
            raise Reject("duplicate JSON key %r" % k)
        d[k] = v
    return d


def load_cert(path):
    try:
        with open(path, "rb") as fh:
            raw = fh.read(4 * 1024 * 1024)
    except OSError:
        raise Reject("cannot read certificate")
    need(len(raw) < 4 * 1024 * 1024, "certificate too large")
    try:
        text = raw.decode("ascii")
    except UnicodeDecodeError:
        raise Reject("certificate is not ASCII")
    try:
        obj = json.loads(text, object_pairs_hook=_pairs, parse_float=_no_float,
                         parse_constant=_no_const)
        canon = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n"
    except (ValueError, RecursionError) as e:
        raise Reject("JSON parse error: %s" % e)
    need(canon == text, "certificate is not in canonical JSON form")
    return obj


def parse_int_str(s):
    need(isinstance(s, str) and len(s) <= 64 and RE_INT.fullmatch(s) is not None, "bad integer string")
    need(s != "-0", "negative zero")
    return int(s)


def parse_rat(s):
    need(isinstance(s, str) and len(s) <= 20000, "bad rational string")
    m = RE_RAT.fullmatch(s)
    need(m is not None, "bad rational %r" % (s,))
    num = int(s.split("/")[0])
    den = int(m.group(2))
    need(s[0] != "-" or num != 0, "negative zero numerator")
    q = Fraction(num, den)
    need(q.numerator == num and q.denominator == den, "rational not in lowest terms: %s" % s)
    return q


def is_plain_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


# ---------------------------------------------------------------- polynomials
# A polynomial is a dict {exponent tuple of length NV: nonzero Fraction/int}.
def padd(a, b):
    r = dict(a)
    for k, v in b.items():
        s = r.get(k, 0) + v
        if s == 0:
            r.pop(k, None)
        else:
            r[k] = s
    return r


def pscale(a, c):
    if c == 0:
        return {}
    return {k: v * c for k, v in a.items()}


def psub(a, b):
    return padd(a, pscale(b, -1))


def pmul(a, b):
    r = {}
    for ka, va in a.items():
        for kb, vb in b.items():
            k = tuple(x + y for x, y in zip(ka, kb))
            s = r.get(k, 0) + va * vb
            if s == 0:
                r.pop(k, None)
            else:
                r[k] = s
    return r


def ppow(a, e):
    r = pconst(1)
    for _ in range(e):
        r = pmul(r, a)
    return r


def pconst(c):
    if c == 0:
        return {}
    return {(0,) * NV: c}


def pvar(name, e=1):
    k = [0] * NV
    k[VIDX[name]] = e
    return {tuple(k): 1}


def pderiv(a, name):
    i = VIDX[name]
    r = {}
    for k, v in a.items():
        if k[i] > 0:
            kk = list(k)
            kk[i] -= 1
            r[tuple(kk)] = v * k[i]
    return r


def pdeg(a, name):
    i = VIDX[name]
    return max([k[i] for k in a] or [-1])


def pcoeff(a, name, e):
    """coefficient of name^e, as polynomial in the other variables"""
    i = VIDX[name]
    r = {}
    for k, v in a.items():
        if k[i] == e:
            kk = list(k)
            kk[i] = 0
            r[tuple(kk)] = v
    return r


def psubst_var(a, name, b):
    """substitute polynomial b for variable name"""
    i = VIDX[name]
    r = {}
    cache = {}
    for k, v in a.items():
        e = k[i]
        if e not in cache:
            cache[e] = ppow(b, e)
        kk = list(k)
        kk[i] = 0
        mono = {tuple(kk): v}
        r = padd(r, pmul(mono, cache[e]))
    return r


def peval_t(a, tv):
    """evaluate a univariate polynomial in t (only t may occur) at a rational"""
    s = Fraction(0)
    for k, v in a.items():
        need(all(k[j] == 0 for j in range(NV) if j != VIDX["t"]), "unexpected variable")
        s += v * Fraction(tv) ** k[VIDX["t"]]
    return s


def parse_poly(obj, expect_vars, label):
    need(isinstance(obj, dict) and set(obj.keys()) == {"vars", "terms"}, label + ": bad poly object")
    need(obj["vars"] == list(expect_vars), label + ": unexpected variable list")
    terms = obj["terms"]
    need(isinstance(terms, list) and len(terms) > 0, label + ": empty term list")
    nv = len(expect_vars)
    out = {}
    prev = None
    for tm in terms:
        need(isinstance(tm, list) and len(tm) == 2, label + ": bad term")
        ex, c = tm
        need(isinstance(ex, list) and len(ex) == nv, label + ": bad exponent vector")
        for e in ex:
            need(is_plain_int(e) and 0 <= e <= 64, label + ": bad exponent")
        cv = parse_int_str(c)
        need(cv != 0, label + ": zero coefficient stored")
        need(prev is None or ex > prev, label + ": terms not strictly sorted")
        prev = ex
        key = [0] * NV
        for vname, e in zip(expect_vars, ex):
            key[VIDX[vname]] = e
        out[tuple(key)] = cv
    return out


# ---------------------------------------------------------------- definitions
def binom(m, r):
    if r < 0 or m < 0 or r > m:
        return 0
    r = min(r, m - r)
    c = 1
    for i in range(r):
        c = c * (m - i) // (i + 1)
    return c


def phi_def():
    y, t, one = pvar("y"), pvar("t"), pconst(1)
    return pmul(padd(one, y), padd(padd(one, y), pmul(t, pmul(y, y))))


def Pw_def():
    z, w, t, one = pvar("z"), pvar("w"), pvar("t"), pconst(1)
    r = pmul(pmul(t, z), ppow(w, 3))
    r = padd(r, pmul(pmul(padd(one, t), z), ppow(w, 2)))
    r = padd(r, pmul(padd(pscale(z, 2), pconst(-1)), w))
    return padd(r, z)


def f_poly_t(N):
    """f(N,t) in Z[t] directly from the definition"""
    r = {}
    for k in range(N // 2 + 1):
        c = binom(2 * N - k, N + k) * binom(N, k)
        if c:
            r = padd(r, pscale(pvar("t", k), c))
    return r


def f_value_def(N, tq):
    """f(N,t) at rational t from the definition, via scaled integers"""
    num, den = tq.numerator, tq.denominator
    K = N // 2
    S = 0
    b2 = binom(2 * N, N)  # C(2N-k, N+k) at k=0
    b1 = 1                # C(N, k) at k=0
    npow = 1
    dpow = den ** K
    for k in range(K + 1):
        S += b2 * b1 * npow * dpow
        if k < K:
            m, r = 2 * N - k, N + k
            b2 = b2 * (m - r) * (m - r - 1) // (m * (r + 1))
            b1 = b1 * (N - k) // (k + 1)
            npow *= num
            dpow //= den
    return Fraction(S, den ** K)


def cubic_disc(a, b, c, d):
    """discriminant of a x^3 + b x^2 + c x + d, coefficients polynomials"""
    terms = [
        pmul(pmul(b, b), pmul(c, c)),
        pscale(pmul(a, ppow(c, 3)), -4),
        pscale(pmul(ppow(b, 3), d), -4),
        pscale(pmul(pmul(a, a), pmul(d, d)), -27),
        pscale(pmul(pmul(a, b), pmul(c, d)), 18),
    ]
    r = {}
    for x in terms:
        r = padd(r, x)
    return r


# ---------------------------------------------------------------- checks
EXPECTED_KEYS = {"schema", "phi", "g", "p", "L", "M", "chi", "Pw", "recurrence",
                 "telescoper_Q", "resultant_cofactor", "alpha_bracket", "beta_issue",
                 "hagihara_alpha_decimal_6", "witnesses", "sanity_N"}


def run(cert_path):
    log = []

    def ok(tag, msg):
        log.append("PASS %s %s" % (tag, msg))

    self_audit(os.path.abspath(__file__))
    ok("A0", "self-audit: no float, no '/', no assert, stdlib-only imports")

    C = load_cert(cert_path)
    need(isinstance(C, dict) and set(C.keys()) == EXPECTED_KEYS, "certificate key set mismatch")
    need(C["schema"] == "hagihara-ex37-pringsheim-v1", "schema tag mismatch")
    ok("A1", "canonical strict JSON, exact key set")

    phi = parse_poly(C["phi"], ("y", "t"), "phi")
    g = parse_poly(C["g"], ("y", "t"), "g")
    p = parse_poly(C["p"], ("t",), "p")
    L = parse_poly(C["L"], ("w", "t"), "L")
    M = parse_poly(C["M"], ("w", "t"), "M")
    chi = parse_poly(C["chi"], ("lam", "t"), "chi")
    Pw = parse_poly(C["Pw"], ("z", "w", "t"), "Pw")
    rec = C["recurrence"]
    need(isinstance(rec, list) and len(rec) == 4, "recurrence must have 4 coefficients")
    A = [parse_poly(x, ("n", "t"), "a%d" % i) for i, x in enumerate(rec)]
    Ql = C["telescoper_Q"]
    need(isinstance(Ql, list) and len(Ql) == 7, "telescoper length")
    Qc = [parse_poly(x, ("n", "t"), "q%d" % i) for i, x in enumerate(Ql)]
    K = parse_poly(C["resultant_cofactor"], ("y", "t"), "K")

    y, t, n, z, w, lam, one = (pvar("y"), pvar("t"), pvar("n"), pvar("z"), pvar("w"),
                               pvar("lam"), pconst(1))

    # --- B1 definitions
    need(phi == phi_def(), "phi is not (1+y)(1+y+t y^2)")
    need(Pw == Pw_def(), "Pw is not the Lagrange equation w = z phi(w)")
    need(Pw == psub(w, pmul(z, psubst_var(phi, "y", w))) or
         Pw == psub(pmul(z, psubst_var(phi, "y", w)), w), "Pw != +-(w - z phi(w))")
    ok("B1", "phi(y)=(1+y)(1+y+t*y^2); Pw(z,w)=z*phi(w)-w")

    # --- B3 saddle polynomial g = y phi' - phi
    need(g == psub(pmul(y, pderiv(phi, "y")), phi), "g != y phi' - phi")
    ok("B3", "g(y,t)=y*phi'(y)-phi(y)=2t y^3+(1+t)y^2-1")

    # --- B4 p and its discriminant role
    p_expect = padd(padd(padd(pvar("t", 3), pscale(pvar("t", 2), -24)), pscale(t, 3)), one)
    need(p == p_expect, "p != t^3-24t^2+3t+1")
    need(pdeg(g, "y") == 3, "g not cubic")
    dg = cubic_disc(pcoeff(g, "y", 3), pcoeff(g, "y", 2), pcoeff(g, "y", 1), pcoeff(g, "y", 0))
    need(dg == pscale(p, 4), "disc_y(g) != 4p")
    ok("B4", "disc_y g = 4 p(t), p = t^3-24t^2+3t+1")

    # --- B5 key inequality certificate: p - 27 t^2 g(w) = L^2 M
    gw = psubst_var(g, "y", w)
    lhs = psub(p, pmul(pscale(pvar("t", 2), 27), gw))
    need(L == padd(padd(pscale(pmul(t, w), 3), one), t), "L != 3tw+1+t")
    need(M == psub(padd(one, t), pscale(pmul(t, w), 6)), "M != 1+t-6tw")
    need(lhs == pmul(pmul(L, L), M), "p - 27 t^2 g(w) != L^2 M")
    # for t<=-1: 27 t^2 g(w) has all coefficients <= 0 as polynomial in (w, s=-t-1>=0)?
    # direct: 27t^2 g(w) = 54 t^3 w^3 + 27 t^2 (1+t) w^2 - 27 t^2 ; each term <= 0 for t<=-1, w>=0
    e27 = pmul(pscale(pvar("t", 2), 27), gw)
    need(e27 == padd(padd(pscale(pmul(pvar("t", 3), pvar("w", 3)), 54),
                          pscale(pmul(pmul(pvar("t", 2), padd(one, t)), pvar("w", 2)), 27)),
                     pscale(pvar("t", 2), -27)), "27t^2 g(w) expansion mismatch")
    ok("B5", "p(t)-27t^2 g(w,t) = (3tw+1+t)^2 (1+t-6tw)  [=> g<0 on w>=0 for t<alpha]")

    # --- B6 monotonicity, root isolation, irreducibility of p
    dp = pderiv(p, "t")
    dp_neg = psubst_var(dp, "t", pscale(t, -1))  # p'(-s) as polynomial in s (stored in t)
    need(len(dp_neg) == 3 and all(vv > 0 for vv in dp_neg.values()),
         "p'(-s) does not have three positive coefficients")
    need(peval_t(p, -1) == -27 and peval_t(p, 0) == 1, "p(-1), p(0) values")
    need(peval_t(p, 1) != 0 and peval_t(p, -1) != 0, "p has a rational root")
    lo = parse_rat(C["alpha_bracket"][0]) if isinstance(C["alpha_bracket"], list) and \
        len(C["alpha_bracket"]) == 2 else None
    need(lo is not None, "alpha_bracket malformed")
    hi = parse_rat(C["alpha_bracket"][1])
    need(Fraction(-1) < lo < hi < 0, "alpha bracket not inside (-1,0)")
    need(peval_t(p, lo) < 0 < peval_t(p, hi), "alpha bracket does not bracket the root")
    need((lo, hi) == (Fraction(-694723988058456011, 2**62),
                      Fraction(-2778895952233824043, 2**64)), "release bracket changed")
    ha = parse_rat(C["hagihara_alpha_decimal_6"])
    need(ha == Fraction(-150645, 1000000), "quoted alpha decimal changed")
    need(abs(lo - ha) * 1000000 < 1 and abs(hi - ha) * 1000000 < 1, "alpha not ~ -0.150645")
    beta = parse_rat(C["beta_issue"])
    need(beta == Fraction(-200065405507, 2 ** 40), "issue beta changed")
    need(Fraction(-1) < beta < lo, "beta not below alpha")
    ok("B6", "p strictly increasing on t<=0, unique root alpha in (%s,%s) of width<=2^-60; "
       "p irreducible over Q; -1<beta<alpha" % (C["alpha_bracket"][0], C["alpha_bracket"][1]))

    # --- B7 characteristic polynomial chi (Hagihara's limits) and its discriminant
    chi_expect = {}
    hp2 = pscale(padd(padd(pvar("t", 2), pscale(t, -22)), one), -1)   # 4t*p2 = -(t^2-22t+1)
    hp1 = pscale(padd(padd(pscale(pvar("t", 2), 11), pscale(t, -11)), pconst(2)), 2)  # 4t*p1
    hp0 = pmul(padd(pscale(t, 4), pconst(-1)), pvar("t", 2))          # 4t*p0
    chi_expect = padd(chi_expect, pmul(pscale(t, 4), pvar("lam", 3)))
    chi_expect = psub(chi_expect, pmul(hp2, pvar("lam", 2)))
    chi_expect = psub(chi_expect, pmul(hp1, lam))
    chi_expect = psub(chi_expect, hp0)
    need(chi == chi_expect, "chi != 4t(lam^3 - p2 lam^2 - p1 lam - p0) with Hagihara's limits")
    dchi = cubic_disc(pcoeff(chi, "lam", 3), pcoeff(chi, "lam", 2), pcoeff(chi, "lam", 1),
                      pcoeff(chi, "lam", 0))
    need(dchi == pscale(ppow(p, 3), 16), "disc_lam chi != 16 p^3")
    need(pcoeff(chi, "lam", 0) == psub(pvar("t", 2), pscale(pvar("t", 3), 4)),
         "chi(0) != t^2 - 4t^3")
    need(pcoeff(chi, "lam", 3) == pscale(t, 4), "lead coeff of chi != 4t")
    ok("B7", "chi(lam)=4t*lam^3+(t^2-22t+1)lam^2-(22t^2-22t+4)lam+t^2-4t^3; disc=16p^3; "
       "chi(0)>0>lead for t<0")

    # --- B8 branch points of w(z): disc_w Pw = z * z^3 chi(1/z)
    dpw = cubic_disc(pcoeff(Pw, "w", 3), pcoeff(Pw, "w", 2), pcoeff(Pw, "w", 1), pcoeff(Pw, "w", 0))
    rev = {}
    for k, vv in chi.items():
        kk = list(k)
        e = kk[VIDX["lam"]]
        need(e <= 3, "chi degree")
        kk[VIDX["lam"]] = 0
        kk[VIDX["z"]] = 3 - e
        rev[tuple(kk)] = vv
    need(dpw == pmul(z, rev), "disc_w(Pw) != z * z^3 chi(1/z)")
    need(pcoeff(Pw, "w", 3) == pmul(t, z), "leading coefficient of Pw in w != t z")
    ok("B8", "disc_w(t z w^3+(1+t)z w^2+(2z-1)w+z) = z * z^3*chi(1/z)")

    # --- B9 saddle values: y^3 chi(phi/y) = g * K   (so phi(tau)/tau is a root of chi)
    E = {}
    for e in range(4):
        E = padd(E, pmul(pmul(pcoeff(chi, "lam", e), ppow(phi, e)), pvar("y", 3 - e)))
    need(E == pmul(g, K), "y^3 chi(phi(y)/y) != g * K")
    ok("B9", "y^3*chi(phi(y)/y) = g(y)*K(y): saddle values phi(tau)/tau are roots of chi")

    # --- B10 recurrence via creative telescoping
    Qy = {}
    for i, qq in enumerate(Qc):
        Qy = padd(Qy, pmul(qq, pvar("y", i)))
    lhs = {}
    for j in range(4):
        lhs = padd(lhs, pmul(pmul(A[j], ppow(phi, j)), pvar("y", 3 - j)))
    dphi = pderiv(phi, "y")
    rhs = pmul(pmul(y, pderiv(Qy, "y")), phi)
    rhs = padd(rhs, pmul(pmul(pmul(padd(n, one), Qy), dphi), y))
    rhs = psub(rhs, pmul(pmul(padd(n, pconst(3)), Qy), phi))
    need(lhs == rhs, "telescoping identity fails")
    need(any(A[3]), "a3 is zero")
    ok("B10", "sum_j a_j(n,t) phi^j y^(3-j) = y^(n+4) phi^(-n) d/dy[Q phi^(n+1) y^(-n-3)] "
       "=> sum_j a_j(n,t) f(n+j,t) = 0 for all n>=0")
    # --- B2 sanity: f(N,t) = [y^N] phi^N and Lagrange F = z w'/w, for N <= sanity_N
    SN = C["sanity_N"]
    need(is_plain_int(SN) and SN == 36, "release requires sanity_N=36")
    fpolys = [f_poly_t(N) for N in range(SN + 1)]
    phik = pconst(1)
    for N in range(SN + 1):
        need(pcoeff(phik, "y", N) == fpolys[N], "f(%d,t) != [y^%d]phi^%d" % (N, N, N))
        phik = pmul(phik, phi)
    # w(z) = z u(z), u = phi(w) truncated; series coefficients are polynomials in t
    u = [pconst(1)] + [{} for _ in range(SN)]
    phi_c = [pcoeff(phi, "y", e) for e in range(4)]
    for _ in range(SN + 1):
        wser = [{}] + u[:SN]  # w = z*u, truncated to degree SN
        new = [{} for _ in range(SN + 1)]
        powk = [pconst(1)] + [{} for _ in range(SN)]
        for e in range(4):
            for i in range(SN + 1):
                if powk[i]:
                    new[i] = padd(new[i], pmul(phi_c[e], powk[i]))
            nxt = [{} for _ in range(SN + 1)]
            for i in range(SN + 1):
                if powk[i]:
                    for j in range(SN + 1 - i):
                        if wser[j]:
                            nxt[i + j] = padd(nxt[i + j], pmul(powk[i], wser[j]))
            powk = nxt
        u = new
    # F = z w'/w = 1 + z u'/u ; compute v = 1/u (u0 = 1)
    v = [pconst(1)] + [{} for _ in range(SN)]
    for i in range(1, SN + 1):
        s = {}
        for j in range(1, i + 1):
            s = padd(s, pmul(u[j], v[i - j]))
        v[i] = pscale(s, -1)
    zup = [{}] + [pscale(u[i], i) for i in range(1, SN + 1)]
    for N in range(SN + 1):
        c = pconst(1) if N == 0 else {}
        for j in range(N + 1):
            c = padd(c, pmul(zup[j], v[N - j]))
        need(c == fpolys[N], "Lagrange identity fails at N=%d" % N)
    ok("B2", "f(N,t)=[y^N]phi^N and f(N,t)=[z^N] z w'/w in Z[t] for 0<=N<=%d" % SN)

    # sanity on data
    for N in range(SN - 2):
        s = {}
        for j in range(4):
            s = padd(s, pmul(psubst_var(A[j], "n", pconst(N)), fpolys[N + j]))
        need(s == {}, "recurrence fails on data at n=%d" % N)
    # leading n^3 coefficients = 2 p(t) * chi coefficients
    for j in range(4):
        need(pdeg(A[j], "n") <= 3, "a_j degree in n > 3")
        need(pcoeff(A[j], "n", 3) == pmul(pscale(p, 2), pcoeff(chi, "lam", j)),
             "n^3 coefficient of a_%d != 2p*[lam^%d]chi" % (j, j))
    ok("B11", "recurrence verified on data n<=%d; n^3-coefficients = 2p(t)*chi => "
       "characteristic polynomial is Hagihara's chi" % (SN - 3))

    # --- B12 witnesses
    W = C["witnesses"]
    parameters = ["-1/2", "-4/25", "-17/100", "-33/200", "-31/200", "-153/1000"]
    need(isinstance(W, list) and len(W) == len(parameters), "release witness count")
    seen = set()
    in_gap = 0
    for wd, parameter in zip(W, parameters):
        need(isinstance(wd, dict) and set(wd.keys()) == {"t", "n_first_negative", "f_value"},
             "witness keys")
        tq = parse_rat(wd["t"])
        need(wd["t"] == parameter, "release witness parameter")
        N = wd["n_first_negative"]
        need(is_plain_int(N) and 3 <= N <= 20000, "witness n range")
        need(Fraction(-1) < tq < lo, "witness t not in (-1, alpha)")
        need(tq not in seen, "duplicate witness t")
        seen.add(tq)
        fv = parse_rat(wd["f_value"])
        fd = f_value_def(N, tq)
        need(fd == fv, "witness f value mismatch at t=%s" % wd["t"])
        need(fd < 0, "witness value not negative")
        # first negativity via exact recurrence with common denominator
        num, den = tq.numerator, tq.denominator
        Ai = [{}, {}, {}, {}]
        for j in range(4):
            Ai[j] = A[j]
        xs = [f_value_def(m, tq) for m in range(3)]
        for m in range(3):
            need(xs[m] > 0, "early term not positive")
        D = xs[0].denominator * xs[1].denominator * xs[2].denominator
        X = [xs[0].numerator * (D // xs[0].denominator), xs[1].numerator * (D // xs[1].denominator),
             xs[2].numerator * (D // xs[2].denominator)]
        deg_t = max(pdeg(Ai[j], "t") for j in range(4))
        # integer coefficient evaluators: den^deg_t * a_j(m, num/den)
        coef = []
        for j in range(4):
            cj = {}
            for k, vv in Ai[j].items():
                en, et = k[VIDX["n"]], k[VIDX["t"]]
                cj[en] = cj.get(en, 0) + vv * num ** et * den ** (deg_t - et)
            coef.append(cj)
        for m in range(0, N - 2):
            ev = [sum(c * m ** e for e, c in coef[j].items()) for j in range(4)]
            need(ev[3] != 0, "a3 vanishes at m=%d" % m)
            nx = -(ev[0] * X[0] + ev[1] * X[1] + ev[2] * X[2])
            D = D * ev[3]
            X = [X[1] * ev[3], X[2] * ev[3], nx]
            idx = m + 3
            sgn = (nx > 0) == (D > 0)
            if idx < N:
                need(nx != 0 and sgn, "term %d not positive at t=%s" % (idx, wd["t"]))
        need(Fraction(X[2], D) == fd, "recurrence value != definition value at N")
        if tq > beta:
            in_gap += 1
    ok("B12", "%d exact witnesses: f(N,t)<0 from the definition, f(m,t)>0 for m<N via the "
       "proved recurrence; %d of them lie in the former gap (beta, alpha)" % (len(W), in_gap))
    return log


def main():
    if len(sys.argv) > 2:
        print("REJECT: expected at most one certificate path")
        return 1
    cert = sys.argv[1] if len(sys.argv) > 1 else DEFAULT_CERT
    try:
        log = run(cert)
    except Reject as e:
        sys.stdout.write("REJECT: %s\n" % e)
        return 1
    except Exception as e:  # pragma: no cover
        sys.stdout.write("CRASH: %s: %s\n" % (type(e).__name__, e))
        return 3
    for line in log:
        sys.stdout.write(line + "\n")
    sys.stdout.write("ACCEPT: all %d checks passed\n" % len(log))
    return 0


if __name__ == "__main__":
    sys.exit(main())
