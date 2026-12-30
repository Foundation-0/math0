#!/usr/bin/env python3
"""verify_conj33_complete.py -- trusted zero-float verifier for the Hagihara Conjecture 3.3 certificate.

Target: Hagihara, arXiv:2611.10920v2, Conjecture 3.3 (all cases), via the Dominant-Pair Lemma
and the regime reductions of HAGIHARA_CONJ33_COMPLETE_REPORT.md.

Only int and fractions.Fraction are used.  No float, no '/' operator, no assert.
The script audits its own source (AST) before doing anything else.
Usage:  python3 -I -B verify_conj33_complete.py [path/to/conj33_certificate.json]
"""
import ast
import os
import re
import stat
import sys
from fractions import Fraction

ALLOWED_IMPORTS = {"ast", "os", "re", "stat", "sys", "fractions"}
BANNED_NAMES = {"float", "eval", "exec", "compile", "__import__", "complex", "input", "globals"}

FORMAT = "hagihara-conj33-complete-v1"

MANIFEST = {
    "checks": ["V00", "V01", "V02", "V03", "V04", "V05", "V06", "V07", "V08", "V09",
               "V10", "V11", "V12", "V13"],
    "witnesses": ["W1", "W1c", "W2", "W2c", "W3", "W4", "W5", "W6", "W7", "W8", "W9", "W10",
                  "W11", "W12", "W13", "W14"],
    "orbits": ["O1", "O2", "O3", "O4"],
}

STATEMENTS = {
    "MAIN": ("Conjecture 3.3 of arXiv:2611.10920v2 holds: if -1/3-1/(9x^2) <=_3 P <_2 1-2/x and "
             "0 not in Q(N), then (5) has a robustly ultimately positive solution iff condition (II) "
             "of Theorem 3.1 holds. Moreover, if (II) fails, all ultimately positive solutions lie "
             "in one 1-dimensional subspace."),
    "DPL": ("Dominant-Pair Lemma: r(n+1)=rho r+e_r, w(n+1)=lambda w+e_w, |e|<=eps(|r|+|w|), "
            "delta=|lambda|-|rho|>0, eps/delta->0, sum delta/|lambda|=inf, 0<psi=Arg lambda, "
            "limsup psi<pi/2, eps/(|lambda| psi)->0, sum psi=inf, observable g=2Re(t w)+l with "
            "t!=0, |l|<=theta_n|w|+Theta|r|, theta_n->0: eventually positive solutions span <=1 dim."),
    "QINF": "Lemma Qinf: if P(n)<=1 and Q(n)<=-3 for all n>=N then (5) has no ultimately positive solution.",
    "POINC": ("Lemma P: if Q->q0 finite with q0<r0(p0) (r0(-1/3)=1/27) then the companion limit has a "
              "real root z<-p0 and a strictly dominant non-real pair with positive real part."),
    "EULER3": ("(II-3), failure at x^-3: Phi(1+tau)=tau^3-s tau-C has one real root tau_r<0 and a "
               "non-real pair with real part -tau_r/2, iff C+2t^3<0 iff Hagihara's Q>=_4 R_P fails at x^-3."),
    "CUBE": ("p0=-1/3, A=-kappa n^e(1+O(1/n)), e in {-1,-2}, B/h^2->0, h=kappa^(1/3)n^(e/3): "
             "M0 eigenvalues -1, e^(+-i pi/3); DPL applies."),
    "II1": ("(II-1), a in (1/3,1]: failure at x^-1 (sqrt n regime) or x^-2 (Euler regime) gives a "
            "non-real slow pair dominating the fast mode 1-k after the refined coordinates (u,v',phi')."),
}

PROTO = {"orbit_nmax": 300, "series_T_euler": 5, "series_T_sqrt": 9, "series_T_K": 6}


class Reject(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise Reject(msg)


# =====================================================================  self audit
def self_audit(source):
    tree = ast.parse(source)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            raise Reject("self-audit: float/complex literal")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise Reject("self-audit: '/' operator")
        if isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            raise Reject("self-audit: '/=' operator")
        if isinstance(node, ast.Assert):
            raise Reject("self-audit: assert statement")
        if isinstance(node, ast.Name) and node.id in BANNED_NAMES:
            raise Reject("self-audit: banned name %s" % node.id)
        if isinstance(node, ast.Attribute) and node.attr in ("__truediv__", "__rtruediv__"):
            raise Reject("self-audit: truediv attribute")
        if isinstance(node, ast.Import):
            for al in node.names:
                if al.name.split(".")[0] not in ALLOWED_IMPORTS:
                    raise Reject("self-audit: import %s" % al.name)
        if isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] not in ALLOWED_IMPORTS:
                raise Reject("self-audit: from-import %s" % node.module)
    return True


# =====================================================================  strict JSON
_WS = " \t\n\r"
_INT_RE = r"-?(0|[1-9][0-9]*)"
_RAT_RE = r"-?(0|[1-9][0-9]*)(/[1-9][0-9]*)?"


class _Parser:
    def __init__(self, text):
        self.s = text
        self.i = 0
        self.depth = 0

    def ws(self):
        while self.i < len(self.s) and self.s[self.i] in _WS:
            self.i += 1

    def peek(self):
        need(self.i < len(self.s), "json: unexpected end")
        return self.s[self.i]

    def value(self):
        self.ws()
        c = self.peek()
        if c == "{":
            return self.obj()
        if c == "[":
            return self.arr()
        if c == '"':
            return self.string()
        if c in "-0123456789":
            return self.number()
        for lit, val in (("true", True), ("false", False), ("null", None)):
            if self.s.startswith(lit, self.i):
                self.i += len(lit)
                return val
        raise Reject("json: bad token at %d" % self.i)

    def obj(self):
        self.depth += 1
        need(self.depth < 64, "json: too deep")
        self.i += 1
        out = {}
        self.ws()
        if self.peek() == "}":
            self.i += 1
            self.depth -= 1
            return out
        while True:
            self.ws()
            need(self.peek() == '"', "json: key must be string")
            k = self.string()
            need(k not in out, "json: duplicate key %r" % k)
            self.ws()
            need(self.peek() == ":", "json: expected ':'")
            self.i += 1
            out[k] = self.value()
            self.ws()
            c = self.peek()
            self.i += 1
            if c == "}":
                self.depth -= 1
                return out
            need(c == ",", "json: expected ',' in object")

    def arr(self):
        self.depth += 1
        need(self.depth < 64, "json: too deep")
        self.i += 1
        out = []
        self.ws()
        if self.peek() == "]":
            self.i += 1
            self.depth -= 1
            return out
        while True:
            out.append(self.value())
            self.ws()
            c = self.peek()
            self.i += 1
            if c == "]":
                self.depth -= 1
                return out
            need(c == ",", "json: expected ',' in array")

    def string(self):
        self.i += 1
        buf = []
        while True:
            need(self.i < len(self.s), "json: unterminated string")
            c = self.s[self.i]
            if c == '"':
                self.i += 1
                return "".join(buf)
            need(ord(c) >= 0x20, "json: raw control char")
            need(not (0xD800 <= ord(c) <= 0xDFFF), "json: raw surrogate")
            if c == "\\":
                self.i += 1
                e = self.peek()
                self.i += 1
                simple = {'"': '"', "\\": "\\", "/": "/", "b": "\b", "f": "\f", "n": "\n",
                          "r": "\r", "t": "\t"}
                if e in simple:
                    buf.append(simple[e])
                elif e == "u":
                    cp = self.hex4()
                    if 0xD800 <= cp <= 0xDBFF:
                        need(self.s.startswith("\\u", self.i), "json: lone high surrogate")
                        self.i += 2
                        lo = self.hex4()
                        need(0xDC00 <= lo <= 0xDFFF, "json: bad low surrogate")
                        cp = 0x10000 + ((cp - 0xD800) << 10) + (lo - 0xDC00)
                    else:
                        need(not (0xDC00 <= cp <= 0xDFFF), "json: lone low surrogate")
                    buf.append(chr(cp))
                else:
                    raise Reject("json: bad escape")
            else:
                buf.append(c)
                self.i += 1

    def hex4(self):
        h = self.s[self.i:self.i + 4]
        need(re.fullmatch(r"[0-9a-fA-F]{4}", h) is not None, "json: bad \\u escape")
        self.i += 4
        return int(h, 16)

    def number(self):
        j = self.i
        while j < len(self.s) and self.s[j] in "+-0123456789.eE":
            j += 1
        tok = self.s[self.i:j]
        need(re.fullmatch(_INT_RE, tok) is not None, "json: only plain integers allowed: %r" % tok)
        need(tok != "-0", "json: -0 not allowed")
        self.i = j
        return int(tok)


def strict_json(text):
    need(not text.startswith("\ufeff"), "json: BOM")
    p = _Parser(text)
    v = p.value()
    p.ws()
    need(p.i == len(text), "json: trailing data")
    return v


_ESC = {'"': '\\"', "\\": "\\\\", "\n": "\\n", "\r": "\\r", "\t": "\\t", "\b": "\\b", "\f": "\\f"}


def _canon_str(x):
    out = ['"']
    for ch in x:
        o = ord(ch)
        if ch in _ESC:
            out.append(_ESC[ch])
        elif o < 0x20 or o > 0x7E:
            if o > 0xFFFF:
                o -= 0x10000
                out.append("\\u%04x\\u%04x" % (0xD800 + (o >> 10), 0xDC00 + (o & 0x3FF)))
            else:
                out.append("\\u%04x" % o)
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


def canon(v, lvl=0):
    """canonical serialisation (= json.dumps(v, indent=1, sort_keys=True, ensure_ascii=True))."""
    pad = "\n" + " " * (lvl + 1)
    end = "\n" + " " * lvl
    if v is None:
        return "null"
    if v is True:
        return "true"
    if v is False:
        return "false"
    if type(v) is int:
        return str(v)
    if type(v) is str:
        return _canon_str(v)
    if type(v) is list:
        if not v:
            return "[]"
        return "[" + ",".join(pad + canon(x, lvl + 1) for x in v) + end + "]"
    if type(v) is dict:
        if not v:
            return "{}"
        return "{" + ",".join(pad + _canon_str(k) + ": " + canon(v[k], lvl + 1) for k in sorted(v)) + end + "}"
    raise Reject("canon: unsupported type")


MAX_CERT_BYTES = 1 << 20


def read_cert(path):
    """the certificate must be a regular, non-symlink file of bounded size, strict UTF-8, and
    byte-identical to its canonical serialisation."""
    st = os.lstat(path)
    need(not stat.S_ISLNK(st.st_mode), "file: symlink not allowed")
    need(stat.S_ISREG(st.st_mode), "file: not a regular file")
    need(0 < st.st_size <= MAX_CERT_BYTES, "file: size out of range")
    with open(path, "rb") as fh:
        raw = fh.read(MAX_CERT_BYTES + 1)
    need(len(raw) == st.st_size, "file: size changed while reading")
    try:
        text = raw.decode("utf-8", "strict")
    except UnicodeDecodeError:
        raise Reject("file: not strict UTF-8")
    c = strict_json(text)
    need(text == canon(c) + "\n", "json: not in canonical form (indent=1, sorted keys, ASCII, final newline)")
    return c


def obj(x, keys, where):
    need(type(x) is dict, "%s: not an object" % where)
    need(set(x.keys()) == set(keys), "%s: keys %s != %s" % (where, sorted(x.keys()), sorted(keys)))
    return x


def jint(x, where):
    need(type(x) is int, "%s: not an int" % where)
    return x


def jstr(x, where):
    need(type(x) is str, "%s: not a string" % where)
    return x


def jlist(x, where):
    need(type(x) is list, "%s: not a list" % where)
    return x


def rat(x, where):
    need(type(x) is str, "%s: rational must be a string" % where)
    need(re.fullmatch(_RAT_RE, x) is not None, "%s: bad rational %r" % (where, x))
    need(x != "-0" and not x.startswith("-0/"), "%s: negative zero" % where)
    if "/" in x:
        a, b = x.split("/")
        fa, fb = int(a), int(b)
        need(fb > 1, "%s: denominator must be > 1" % where)
        need(fa != 0, "%s: zero with denominator" % where)
        need(_gcd(abs(fa), fb) == 1, "%s: not in lowest terms" % where)
        return Fraction(fa, fb)
    return Fraction(int(x))


def _gcd(a, b):
    while b:
        a, b = b, a % b
    return a


def rinv(q):
    q = Fraction(q)
    need(q != 0, "division by zero")
    return Fraction(q.denominator, q.numerator)


# =====================================================================  Laurent polynomials
# A Laurent polynomial is a dict {monomial: Fraction}; a monomial is a sorted tuple of
# (name, nonzero int exponent) pairs.  Negative exponents are allowed (invertible symbols).
def _clean(d):
    return {k: v for k, v in d.items() if v != 0}


def PC(c):
    return _clean({(): Fraction(c)})


def PV(name, e=1):
    return {((name, e),): Fraction(1)}


def _mono_mul(m1, m2):
    d = dict(m1)
    for n, e in m2:
        d[n] = d.get(n, 0) + e
    return tuple(sorted((n, e) for n, e in d.items() if e != 0))


def padd(*ps):
    r = {}
    for p in ps:
        for k, v in p.items():
            r[k] = r.get(k, 0) + v
    return _clean(r)


def pneg(a):
    return {k: -v for k, v in a.items()}


def psub(a, b):
    return padd(a, pneg(b))


def pmul(*ps):
    r = PC(1)
    for p in ps:
        out = {}
        for k1, v1 in r.items():
            for k2, v2 in p.items():
                k = _mono_mul(k1, k2)
                out[k] = out.get(k, 0) + v1 * v2
        r = _clean(out)
    return r


def psc(a, c):
    return _clean({k: v * Fraction(c) for k, v in a.items()})


def ppow(a, e):
    r = PC(1)
    for _ in range(e):
        r = pmul(r, a)
    return r


def pzero(a):
    return len(a) == 0


def peq(a, b):
    return pzero(psub(a, b))


def psubs(a, name, val):
    """substitute symbol `name` (nonnegative exponents only) by Laurent polynomial val."""
    r = {}
    for k, v in a.items():
        e = 0
        rest = []
        for n, x in k:
            if n == name:
                e = x
            else:
                rest.append((n, x))
        need(e >= 0, "psubs: negative exponent of %s" % name)
        r = padd(r, pmul({tuple(rest): v}, ppow(val, e)))
    return r


def pinv_mono(a):
    """inverse of a single monomial with nonzero coefficient."""
    need(len(a) == 1, "pinv_mono: not a monomial")
    (k, v), = a.items()
    return {tuple((n, -e) for n, e in k): rinv(v)}


def load_poly(x, where):
    """JSON form: list of [rational-string, [[name, exp], ...]] with sorted distinct names."""
    jlist(x, where)
    out = {}
    for t in x:
        jlist(t, where)
        need(len(t) == 2, "%s: term must be [coef, mono]" % where)
        c = rat(t[0], where)
        need(c != 0, "%s: zero coefficient term" % where)
        jlist(t[1], where)
        mono = []
        for ve in t[1]:
            jlist(ve, where)
            need(len(ve) == 2, "%s: var entry" % where)
            nm = jstr(ve[0], where)
            need(re.fullmatch(r"[a-z][a-z0-9]{0,7}", nm) is not None, "%s: bad var name" % where)
            ex = jint(ve[1], where)
            need(ex != 0, "%s: zero exponent" % where)
            mono.append((nm, ex))
        names = [m[0] for m in mono]
        need(names == sorted(names) and len(set(names)) == len(names), "%s: mono not canonical" % where)
        key = tuple(mono)
        need(key not in out, "%s: duplicate monomial" % where)
        out[key] = c
    return out


# =====================================================================  truncated series in eps
class Ser:
    """sum_{p < T} c_p eps^p with Laurent-polynomial coefficients (p may be negative)."""

    def __init__(self, d, T):
        self.T = T
        self.d = {p: c for p, c in d.items() if p < T and not pzero(c)}

    def val(self):
        return min(self.d) if self.d else self.T

    def coef(self, p):
        return self.d.get(p, {})


def S_lift(o, T):
    if isinstance(o, Ser):
        return o
    if isinstance(o, dict):
        return Ser({0: o}, T)
    return Ser({0: PC(o)}, T)


def sadd(a, b):
    b = S_lift(b, a.T)
    a = S_lift(a, b.T)
    T = min(a.T, b.T)
    r = dict(a.d)
    for p, c in b.d.items():
        r[p] = padd(r.get(p, {}), c)
    return Ser(r, T)


def sneg(a):
    return Ser({p: pneg(c) for p, c in a.d.items()}, a.T)


def ssub(a, b):
    return sadd(a, sneg(S_lift(b, a.T)))


def smul(a, b):
    b = S_lift(b, a.T)
    a = S_lift(a, b.T)
    va, vb = a.val(), b.val()
    T = min(a.T + vb, b.T + va)
    r = {}
    for p1, c1 in a.d.items():
        for p2, c2 in b.d.items():
            if p1 + p2 < T:
                r[p1 + p2] = padd(r.get(p1 + p2, {}), pmul(c1, c2))
    return Ser(r, T)


def smulp(a, poly):
    return Ser({p: pmul(c, poly) for p, c in a.d.items()}, a.T)


def binom_ser(alpha, q, T):
    """(1 + eps^q)^alpha, alpha rational."""
    alpha = Fraction(alpha)
    r = {}
    c = Fraction(1)
    j = 0
    while q * j < T:
        r[q * j] = PC(c)
        c = c * (alpha - j) * Fraction(1, j + 1)
        j += 1
    return Ser(r, T)


def seq_ser(name, q, T, start, shifted):
    """sum_{j>=start} name_j n^{-j} at n (or at n+1 if shifted), with eps = n^{-1/q}."""
    tot = Ser({}, T)
    j = start
    while q * j < T:
        term = Ser({q * j: PV(name + str(j))}, T)
        if shifted:
            term = smul(term, binom_ser(-j, q, T))
        tot = sadd(tot, term)
        j += 1
    return tot


def ser_matmul(A, B):
    n, m, l = len(A), len(B), len(B[0])
    out = []
    for i in range(n):
        row = []
        for j in range(l):
            acc = Ser({}, A[0][0].T + 64)
            for t in range(m):
                acc = sadd(acc, smul(A[i][t], B[t][j]))
            row.append(acc)
        out.append(row)
    return out


# =====================================================================  univariate rationals in x
def u_trim(a):
    a = [Fraction(c) for c in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def u_eval(a, x):
    r = Fraction(0)
    for c in reversed(a):
        r = r * x + c
    return r


def u_add(a, b):
    n = max(len(a), len(b))
    return u_trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])


def u_mul(a, b):
    if not a or not b:
        return []
    r = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return u_trim(r)


def u_sc(a, c):
    return u_trim([x * c for x in a])


def load_upoly(x, where):
    jlist(x, where)
    a = [rat(c, where) for c in x]
    need(len(a) >= 1 and a[-1] != 0, "%s: polynomial must be nonzero with nonzero top coefficient" % where)
    return a


def rf(num, den):
    return (u_trim(num), u_trim(den))


def rf_add(r1, r2):
    return (u_add(u_mul(r1[0], r2[1]), u_mul(r2[0], r1[1])), u_mul(r1[1], r2[1]))


def rf_sc(r, c):
    return (u_sc(r[0], c), r[1])


def rf_const(c):
    return ([Fraction(c)], [Fraction(1)])


def laurent_inf(r, J):
    """Laurent expansion at x = infinity: dict {e: coef} for e from deg to -J (all entries)."""
    num, den = r
    need(len(den) > 0, "laurent: zero denominator")
    out = {}
    if not num:
        for e in range(-J, 1):
            out[e] = Fraction(0)
        return out
    dn, dd = len(num) - 1, len(den) - 1
    top = dn - dd
    # R(x) = x^top * Nh(y)/Dh(y), y = 1/x, Nh(y) = sum num[dn-i] y^i, Dh similarly
    L = top + J + 1
    Nh = [num[dn - i] if 0 <= dn - i else Fraction(0) for i in range(L)]
    Dh = [den[dd - i] if 0 <= dd - i else Fraction(0) for i in range(L)]
    inv0 = rinv(Dh[0])
    c = []
    for i in range(L):
        acc = Nh[i]
        for j in range(1, i + 1):
            acc -= Dh[j] * c[i - j]
        c.append(acc * inv0)
    for i in range(L):
        out[top - i] = c[i]
    for e in range(-J, 1):
        out.setdefault(e, Fraction(0))
    return out


def leading(exp_dict):
    for e in sorted(exp_dict, reverse=True):
        if exp_dict[e] != 0:
            return e, exp_dict[e]
    return None, Fraction(0)


def int_clear(a):
    """scale a rational polynomial to a primitive integer polynomial (same roots)."""
    L = 1
    for c in a:
        L = L * c.denominator // _gcd(L, c.denominator)
    b = [int(c * L) for c in a]
    g = 0
    for v in b:
        g = _gcd(g, abs(v))
    return [v // g for v in b]


def no_root_in_N(a):
    """exact: polynomial a has no root at x in {0,1,2,...} (rational root theorem)."""
    b = int_clear(a)
    need(len(b) >= 1, "zero polynomial")
    if len(b) == 1:
        return True
    if b[0] == 0:
        return False
    c0 = abs(b[0])
    d = 1
    while d * d <= c0:
        if c0 % d == 0:
            for cand in (d, c0 // d):
                if u_eval([Fraction(v) for v in b], Fraction(cand)) == 0:
                    return False
        d += 1
    return True


# =====================================================================  check bookkeeping
LOG = []


def record(cid, msg):
    LOG.append("%s %s" % (cid, msg))


def X(name, e=1):
    return PV(name, e)


def C_(c):
    return PC(c)


# ---------------------------------------------------------------- V01: triple-root g-form (R1)
def check_V01():
    f0, f1, f2, P, Q = X("f0"), X("f1"), X("f2"), X("pp"), X("qq")
    f3 = padd(f2, pmul(P, f1), pmul(Q, f0))
    g = [psc(f, 3 ** j) for j, f in enumerate((f0, f1, f2, f3))]
    B = padd(psc(P, 9), C_(3))
    A = padd(psc(P, 9), psc(Q, 27), C_(2))
    lhs = padd(g[3], psc(g[2], -3), psc(g[1], 3), pneg(g[0]))
    rhs = padd(pmul(B, psub(g[1], g[0])), pmul(A, g[0]))
    need(peq(lhs, rhs), "V01: g-form identity fails")
    # the characteristic polynomial at the triple root: (l-1/3)^3 = l^3 - l^2 + l/3 - 1/27
    l = X("lam")
    cube = pmul(padd(l, C_(Fraction(-1, 3))), padd(l, C_(Fraction(-1, 3))), padd(l, C_(Fraction(-1, 3))))
    need(peq(cube, padd(ppow(l, 3), pneg(ppow(l, 2)), psc(l, Fraction(1, 3)), C_(Fraction(-1, 27)))),
         "V01: triple root polynomial")
    record("V01", "Delta^3 g = B Delta g + A g for g = 3^n f (B=9P+3, A=9P+27Q+2); (l-1/3)^3 expansion")


# ---------------------------------------------------------------- V02: double-root a-form (R2)
def a_params():
    a = X("a")
    ai = X("a", -1)
    p0 = padd(psc(pmul(a, a), 3), psc(a, -2))
    r0 = padd(ppow(a, 3), pneg(ppow(a, 2)), pneg(pmul(p0, a)))
    k = padd(C_(3), pneg(ai))
    return a, ai, p0, r0, k


def check_V02():
    a, ai, p0, r0, k = a_params()
    f0, f1, f2, P, Q = X("f0"), X("f1"), X("f2"), X("pp"), X("qq")
    f3 = padd(f2, pmul(P, f1), pmul(Q, f0))
    g = [pmul(f, ppow(ai, j)) for j, f in enumerate((f0, f1, f2, f3))]
    d1 = psub(g[1], g[0])
    d2 = padd(g[2], psc(g[1], -2), g[0])
    d3 = padd(g[3], psc(g[2], -3), psc(g[1], 3), pneg(g[0]))
    beta = pmul(psub(P, p0), ppow(ai, 2))
    alpha = pmul(padd(pmul(psub(P, p0), a), Q, pneg(r0)), ppow(ai, 3))
    resid = padd(d3, pmul(k, d2), pneg(pmul(beta, d1)), pneg(pmul(alpha, g[0])))
    need(pzero(resid), "V02: a-form identity fails")
    # s-parametrisation (polynomial identities in s)
    s = X("s")
    a_s = psc(padd(C_(1), s), Fraction(1, 3))
    p0_s = psc(padd(pmul(s, s), C_(-1)), Fraction(1, 3))
    need(pzero(padd(psc(pmul(a_s, a_s), 3), psc(a_s, -2), pneg(p0_s))), "V02: 3a^2-2a-p0")
    need(peq(padd(psc(a_s, 3), C_(-1)), s), "V02: 3a-1 = s")
    r0_s = padd(ppow(a_s, 3), pneg(ppow(a_s, 2)), pneg(pmul(p0_s, a_s)))
    claim = psc(pmul(ppow(padd(C_(1), s), 2), padd(psc(s, 2), C_(-1))), Fraction(-1, 27))
    need(peq(r0_s, claim), "V02: r0 = -(1+s)^2(2s-1)/27")
    claim2 = psc(pmul(ppow(padd(C_(1), s), 2), ppow(s, 3), padd(s, C_(-2))), Fraction(1, 27))
    need(peq(padd(r0_s, ppow(p0_s, 3)), claim2), "V02: r0 + p0^3 = (1+s)^2 s^3 (s-2)/27")
    need(peq(pmul(k, a), padd(psc(a, 3), C_(-1))), "V02: k a = 3a - 1")
    # p0 = -1/3 boundary: r0 = 1/27 = -p0^3
    need(Fraction(1, 27) == -(Fraction(-1, 3) ** 3), "V02: r0(-1/3) = -p0^3")
    record("V02", "Delta^3 g = -k D^2 g + beta Dg + alpha g (g=f/a^n); s-identities incl. r0+p0^3=(1+s)^2 s^3 (s-2)/27")


# ---------------------------------------------------------------- V03: (u, v, phi) system (R3)
def check_V03():
    k, ki = X("k"), X("k", -1)
    be, al = X("be"), X("al")
    g0, g1, g2 = X("g0"), X("g1"), X("g2")
    d1 = psub(g1, g0)
    d2 = padd(g2, psc(g1, -2), g0)
    d3 = padd(pneg(pmul(k, d2)), pmul(be, d1), pmul(al, g0))      # the equation at time n
    g3 = padd(d3, psc(g2, 3), psc(g1, -3), g0)
    d1n = psub(g2, g1)
    d2n = padd(g3, psc(g2, -2), g1)
    u = padd(g0, pmul(d1, ki))
    v = padd(d1, pmul(d2, ki))
    ph = d2
    un = padd(g1, pmul(d1n, ki))
    vn = padd(d1n, pmul(d2n, ki))
    phn = d2n
    L = padd(pmul(be, d1), pmul(al, g0))
    need(peq(un, padd(u, v)), "V03: u(n+1) = u + v")
    need(peq(vn, padd(v, pmul(L, ki))), "V03: v(n+1) = v + L/k")
    need(peq(phn, padd(pmul(padd(C_(1), pneg(k)), ph), L)), "V03: phi(n+1) = (1-k)phi + L")
    need(peq(d1, psub(v, pmul(ph, ki))), "V03: Dg = v - phi/k")
    need(peq(g0, padd(u, pneg(pmul(v, ki)), pmul(ph, ki, ki))), "V03: g = u - v/k + phi/k^2")
    # L in (u, v, phi) coordinates
    Lc = padd(pmul(al, u), pmul(padd(be, pneg(pmul(al, ki))), v),
              pmul(padd(pneg(pmul(be, ki)), pmul(al, ki, ki)), ph))
    need(peq(L, Lc), "V03: L = al u + (be - al/k) v + (-be/k + al/k^2) phi")
    record("V03", "exact (u,v,phi) system for Delta^3 g = -k D^2 g + beta Dg + alpha g")


def det3(M):
    return padd(pmul(M[0][0], psub(pmul(M[1][1], M[2][2]), pmul(M[1][2], M[2][1]))),
                pneg(pmul(M[0][1], psub(pmul(M[1][0], M[2][2]), pmul(M[1][2], M[2][0])))),
                pmul(M[0][2], psub(pmul(M[1][0], M[2][1]), pmul(M[1][1], M[2][0]))))


def matvec(M, v):
    return [padd(*[pmul(M[i][j], v[j]) for j in range(len(v))]) for i in range(len(M))]


# ---------------------------------------------------------------- V04: Euler regime of (II-3) (R4)
def check_V04():
    g0, g1, g2, A, B = X("g0"), X("g1"), X("g2"), X("aa"), X("bb")
    n, ni = X("n"), X("n", -1)
    n1 = padd(n, C_(1))
    g3 = padd(psc(g2, 3), psc(g1, -3), g0, pmul(B, psub(g1, g0)), pmul(A, g0))
    Xn = [g0, pmul(n, psub(g1, g0)), pmul(n, n, padd(g2, psc(g1, -2), g0))]
    Xn1 = [g1, pmul(n1, psub(g2, g1)), pmul(n1, n1, padd(g3, psc(g2, -2), g1))]
    Mx = [[C_(1), ni, {}],
          [{}, padd(C_(1), ni), pmul(n1, ni, ni)],
          [pmul(n1, n1, A), pmul(n1, n1, B, ni), ppow(padd(C_(1), ni), 2)]]
    got = matvec(Mx, Xn)
    for i in range(3):
        need(peq(got[i], Xn1[i]), "V04: exact Euler matrix row %d" % i)
    gm, p2, a3 = X("gm"), X("ptwo"), X("athree")
    M = [[C_(0), C_(1), C_(0)], [C_(0), C_(1), C_(1)], [a3, psc(p2, 9), C_(2)]]
    GI = [[padd(gm if i == j else {}, pneg(M[i][j])) for j in range(3)] for i in range(3)]
    Phi = padd(pmul(gm, padd(gm, C_(-1)), padd(gm, C_(-2))), psc(pmul(p2, gm), -9), pneg(a3))
    need(peq(det3(GI), Phi), "V04: det(gI-M) = Phi")
    tau = X("tau")
    s = padd(C_(1), psc(p2, 9))
    Cc = padd(psc(p2, 9), a3)
    Phi_shift = psubs(Phi, "gm", padd(C_(1), tau))
    need(peq(Phi_shift, padd(ppow(tau, 3), pneg(pmul(s, tau)), pneg(Cc))), "V04: Phi(1+tau)")
    vec = [C_(1), gm, pmul(gm, padd(gm, C_(-1)))]
    Mv = matvec(M, vec)
    need(peq(psub(Mv[0], pmul(gm, vec[0])), {}) and peq(psub(Mv[1], pmul(gm, vec[1])), {}),
         "V04: eigenvector rows 0,1")
    need(peq(psub(Mv[2], pmul(gm, vec[2])), pneg(Phi)), "V04: eigenvector row 2")
    # Hagihara threshold identity with s = 3 t^2
    t, p3, q3 = X("t"), X("pthree"), X("qthree")
    p2t = psc(padd(psc(pmul(t, t), 3), C_(-1)), Fraction(1, 9))
    need(peq(padd(C_(1), psc(p2t, 9)), psc(pmul(t, t), 3)), "V04: 1+9p2 = 3t^2")
    # (2/(81 sqrt3)) (3t^2)^{3/2} = (2/(81 sqrt3)) * 3 sqrt3 t^3 = (2*3/81) t^3
    need(Fraction(2, 81) * 3 == Fraction(2, 27), "V04: radical constant 2*3/81 = 2/27")
    c_h = padd(psc(padd(p2t, p3), Fraction(1, 3)), psc(ppow(t, 3), Fraction(2, 27)))
    C_t = padd(psc(p2t, 9), psc(p3, 9), psc(q3, 27))
    need(peq(psc(padd(q3, c_h), 27), padd(C_t, psc(ppow(t, 3), 2))), "V04: 27(q3+c) = C + 2t^3")
    fac = pmul(ppow(padd(tau, pneg(t)), 2), padd(tau, psc(t, 2)))
    need(peq(fac, padd(ppow(tau, 3), psc(pmul(t, t, tau), -3), psc(ppow(t, 3), 2))),
         "V04: (tau-t)^2(tau+2t)")
    # Phi(1+tau) with s=3t^2 equals (tau-t)^2(tau+2t) - (C + 2t^3), and at tau=-2t equals -(C+2t^3)
    Cs = X("cc")
    lhs = padd(ppow(tau, 3), psc(pmul(t, t, tau), -3), pneg(Cs))
    need(peq(lhs, padd(fac, pneg(padd(Cs, psc(ppow(t, 3), 2))))), "V04: Phi split")
    need(peq(psubs(lhs, "tau", psc(t, -2)), pneg(padd(Cs, psc(ppow(t, 3), 2)))), "V04: value at -2t")
    # for tau >= -2t: (tau-t)^2 (tau+2t) >= 0, so a root needs tau < -2t (sign argument, recorded)
    record("V04", "Euler matrix exact; det(gI-M)=Phi; Phi(1+tau)=tau^3-s tau-C; 27(q3+c)=C+2t^3; "
           "(tau-t)^2(tau+2t) split; eigenvectors (1,g,g(g-1))")


# ---------------------------------------------------------------- V05: cube-root regime (R5)
def check_V05():
    g0, g1, g2, A, B = X("g0"), X("g1"), X("g2"), X("aa"), X("bb")
    h, hi, hq, hqi = X("hh"), X("hh", -1), X("hq"), X("hq", -1)
    g3 = padd(psc(g2, 3), psc(g1, -3), g0, pmul(B, psub(g1, g0)), pmul(A, g0))
    Xn = [g0, pmul(psub(g1, g0), hi), pmul(padd(g2, psc(g1, -2), g0), hi, hi)]
    Xn1 = [g1, pmul(psub(g2, g1), hqi), pmul(padd(g3, psc(g2, -2), g1), hqi, hqi)]
    sg = pmul(h, hqi)
    Mx = [[C_(1), h, {}], [{}, sg, pmul(sg, h)],
          [pmul(sg, sg, A, hi, hi), pmul(sg, sg, B, hi), pmul(sg, sg)]]
    got = matvec(Mx, Xn)
    for i in range(3):
        need(peq(got[i], Xn1[i]), "V05: exact cube-root matrix row %d" % i)
    mu = X("mu")
    M0 = [[C_(0), C_(1), C_(0)], [C_(0), C_(0), C_(1)], [C_(-1), C_(0), C_(0)]]
    MI = [[padd(mu if i == j else {}, pneg(M0[i][j])) for j in range(3)] for i in range(3)]
    need(peq(det3(MI), padd(ppow(mu, 3), C_(1))), "V05: det(mu I - M0) = mu^3+1")
    vec = [C_(1), mu, pmul(mu, mu)]
    Mv = matvec(M0, vec)
    need(pzero(psub(Mv[0], pmul(mu, vec[0]))) and pzero(psub(Mv[1], pmul(mu, vec[1]))), "V05: eig rows")
    need(peq(psub(Mv[2], pmul(mu, vec[2])), pneg(padd(ppow(mu, 3), C_(1)))), "V05: eig row 2")
    # |1 + h w|^2 with w = 1/2 + i sqrt3/2: (1+h/2)^2 + (3/4) h^2
    mod2 = padd(ppow(padd(C_(1), psc(h, Fraction(1, 2))), 2), psc(pmul(h, h), Fraction(3, 4)))
    need(peq(mod2, padd(C_(1), h, pmul(h, h))), "V05: |1+hw|^2 = 1+h+h^2")
    need(peq(psub(mod2, ppow(padd(C_(1), pneg(h)), 2)), psc(h, 3)), "V05: minus (1-h)^2 = 3h")
    need(peq(psub(mod2, ppow(padd(C_(1), psc(h, Fraction(1, 2))), 2)), psc(pmul(h, h), Fraction(3, 4))),
         "V05: minus (1+h/2)^2 = 3h^2/4")
    # w^3 = -1 for w = e^{i pi/3}: represent w = x + i y with x=1/2, y^2=3/4 ; w^3 real part
    x, y2 = Fraction(1, 2), Fraction(3, 4)
    need(x ** 3 - 3 * x * y2 == -1 and 3 * x * x - y2 == 0, "V05: (1/2 + i sqrt3/2)^3 = -1")
    record("V05", "cube-root exact matrix; mu^3+1; eigenvectors (1,mu,mu^2); |1+hw|^2 gaps 3h, 3h^2/4")


# ---------------------------------------------------------------- V06: (II-1) discriminant (R6)
def check_V06():
    a, ai, p0, r0, k = a_params()
    p1, p2, q2 = X("pone"), X("ptwo"), X("qtwo")
    beta1 = pmul(p1, ai, ai)
    alpha2 = pmul(padd(pmul(p2, a), q2), ppow(ai, 3))
    need(peq(padd(k, beta1), pmul(padd(a, p0, p1), ai, ai)), "V06: k + beta1")
    B4 = padd(psc(pmul(padd(psc(a, 3), C_(-1)), p2, a), 4), ppow(padd(a, p0, p1), 2))
    lhs = pmul(ppow(a, 4), padd(ppow(padd(k, beta1), 2), psc(pmul(k, alpha2), 4)))
    need(peq(lhs, padd(B4, psc(pmul(padd(psc(a, 3), C_(-1)), q2), 4))), "V06: discriminant identity")
    need(peq(ppow(padd(psc(a, 3), C_(-1)), 2), padd(C_(1), psc(p0, 3))), "V06: (3a-1)^2 = 1+3p0")
    gm = X("gm")
    Ms = [[C_(0), C_(1)], [pmul(alpha2, pinv_k(k)), padd(C_(1), pmul(beta1, pinv_k(k)))]]
    det2 = psub(pmul(padd(gm, pneg(Ms[0][0])), padd(gm, pneg(Ms[1][1]))), pmul(Ms[0][1], Ms[1][0]))
    need(peq(det2, padd(pmul(gm, gm), pneg(pmul(padd(C_(1), pmul(beta1, pinv_k(k))), gm)),
                        pneg(pmul(alpha2, pinv_k(k))))), "V06: char M_s")
    record("V06", "k+beta1=(a+p0+p1)/a^2; a^4[(k+beta1)^2+4k alpha2] = 4(3a-1)(q2+b) a^0 form; char M_s")


def pinv_k(k):
    # k = 3 - 1/a = (3a-1)/a ; 1/k = a/(3a-1) is not Laurent.  We only need k*(1/k) structure for
    # the 2x2 characteristic polynomial, which is a formal identity in the symbol kinv.
    return X("kinv")


# ---------------------------------------------------------------- V07: cubic modulus identity (R7)
def check_V07():
    u, v, Z = X("u"), X("v"), X("zz")
    z = padd(C_(1), psc(u, -2))
    m2 = padd(pmul(u, u), pmul(v, v))
    p0 = pneg(padd(psc(pmul(u, z), 2), m2))
    q0 = pmul(z, m2)
    need(peq(psub(m2, pmul(z, z)), padd(pneg(p0), pneg(z))), "V07: u^2+v^2-z^2 = -p0-z")
    lhs = pmul(padd(Z, pneg(z)), padd(ppow(padd(Z, pneg(u)), 2), pmul(v, v)))
    rhs = padd(ppow(Z, 3), pneg(ppow(Z, 2)), pneg(pmul(p0, Z)), pneg(q0))
    need(peq(lhs, rhs), "V07: Vieta for z, u +- iv")
    P0, Q0 = X("pz"), X("qz")
    chi = padd(ppow(pneg(P0), 3), pneg(ppow(P0, 2)), pmul(P0, P0), pneg(Q0))
    need(peq(chi, padd(pneg(ppow(P0, 3)), pneg(Q0))), "V07: chi(-p0) = -p0^3 - q0")
    record("V07", "u^2+v^2-z^2 = -p0-z (Vieta, sum of roots 1); chi(-p0) = -p0^3-q0")


def peval_num(a, name, val):
    """substitute symbol `name` (any integer exponent) by a nonzero rational value."""
    val = Fraction(val)
    r = {}
    for k, v in a.items():
        e = 0
        rest = []
        for n, x in k:
            if n == name:
                e = x
            else:
                rest.append((n, x))
        f = val ** e if e >= 0 else rinv(val) ** (-e)
        r = padd(r, {tuple(rest): v * f})
    return r


# ---------------------------------------------------------------- V08: refined (II-1) series (R8)
SERIES_PIN = {  # (regime, i, j) -> minimal claimed truncation order
    ("euler", 0, 0): 5, ("euler", 0, 1): 5, ("euler", 0, 2): 2, ("euler", 1, 0): 3, ("euler", 1, 1): 2,
    ("euler", 1, 2): 2, ("euler", 2, 0): 3, ("euler", 2, 1): 2, ("euler", 2, 2): 2,
    ("sqrt", 0, 0): 9, ("sqrt", 0, 1): 9, ("sqrt", 0, 2): 2, ("sqrt", 1, 0): 4, ("sqrt", 1, 1): 4,
    ("sqrt", 1, 2): 4, ("sqrt", 2, 0): 4, ("sqrt", 2, 1): 2, ("sqrt", 2, 2): 4,
}


def refined_N(q, T, j0):
    k, ki = X("k"), X("k", -1)
    one = Ser({0: C_(1)}, T)
    zero = Ser({}, T)
    be = seq_ser("b", q, T, 1, False)
    be1 = seq_ser("b", q, T, 1, True)
    al = seq_ser("a", q, T, j0, False)
    al1 = seq_ser("a", q, T, j0, True)

    def nu(alx):
        return smulp(alx, ki)

    def mu(bex, alx):
        return sadd(smulp(bex, psc(ppow(ki, 3), -1)), smulp(alx, ppow(ki, 4)))
    Bv = ssub(be, smulp(al, ki))
    Bp = sadd(smulp(be, pneg(ki)), smulp(al, pmul(ki, ki)))
    G = [[one, one, zero],
         [smulp(al, ki), sadd(one, smulp(Bv, ki)), smulp(Bp, ki)],
         [al, Bv, sadd(Ser({0: padd(C_(1), pneg(k))}, T), Bp)]]
    m0, n0, m1, n1 = mu(be, al), nu(al), mu(be1, al1), nu(al1)
    R = [[one, zero, zero], [zero, one, sneg(m0)], [n0, zero, one]]
    Ri = [[one, zero, zero], [sneg(smul(m1, n1)), one, m1], [sneg(n1), zero, one]]
    return ser_matmul(Ri, ser_matmul(G, R))


def load_ser_claim(cl, where):
    obj(cl, ["id", "regime", "entry", "upto", "coeffs"], where)
    cid = jstr(cl["id"], where)
    reg = jstr(cl["regime"], where)
    need(reg in ("euler", "sqrt"), "%s: regime" % where)
    ent = jlist(cl["entry"], where)
    need(len(ent) == 2 and all(type(v) is int and 0 <= v <= 2 for v in ent), "%s: entry" % where)
    need(cid == "%s_N%d%d" % (reg, ent[0], ent[1]), "%s: id must be <regime>_N<i><j>" % where)
    upto = jint(cl["upto"], where)
    co = {}
    for pc in jlist(cl["coeffs"], where):
        jlist(pc, where)
        need(len(pc) == 2, "%s: coeff pair" % where)
        p = jint(pc[0], where)
        need(0 <= p < upto, "%s: coefficient power outside [0, upto)" % where)
        need(p not in co, "%s: duplicate power" % where)
        poly = load_poly(pc[1], where)
        need(not pzero(poly), "%s: zero coefficient listed" % where)
        co[p] = poly
    return reg, ent[0], ent[1], upto, co


def check_V08(c):
    claims = jlist(c["series_claims"], "series_claims")
    comp = {"euler": refined_N(1, PROTO["series_T_euler"], 2), "sqrt": refined_N(2, PROTO["series_T_sqrt"], 1)}
    Tm = {"euler": PROTO["series_T_euler"], "sqrt": PROTO["series_T_sqrt"]}
    seen = set()
    for idx, cl in enumerate(claims):
        reg, i, j, upto, co = load_ser_claim(cl, "series_claims[%d]" % idx)
        key = (reg, i, j)
        need(key not in seen, "V08: duplicate claim %s" % (key,))
        seen.add(key)
        need(upto >= SERIES_PIN[key], "V08: claim %s weaker than pinned order" % (key,))
        need(upto <= Tm[reg], "V08: claim %s beyond computed truncation" % (key,))
        ent = comp[reg][i][j]
        need(ent.T >= upto, "V08: internal truncation too small for %s" % (key,))
        for p in range(ent.val() if ent.d else 0, upto):
            need(peq(ent.coef(p), co.get(p, {})), "V08: %s coefficient of eps^%d" % (key, p))
        for p in co:
            need(peq(ent.coef(p), co[p]), "V08: %s listed coefficient eps^%d" % (key, p))
        need(ent.val() >= 0 or not ent.d, "V08: negative powers")
    need(seen == set(SERIES_PIN), "V08: claim set incomplete")
    record("V08", "refined coordinates N = R(n+1)^-1 G R(n): %d entry claims (Euler eps=1/n, sqrt eps=n^-1/2)" % len(seen))
    return comp


# ---------------------------------------------------------------- V09: sqrt-n K-transform (R9)
def check_V09(c, comp):
    kt = obj(c["k_transform"], ["c", "upto", "Z"], "k_transform")
    cK = load_poly(kt["c"], "k_transform.c")
    upto = jint(kt["upto"], "k_transform.upto")
    need(upto >= 3, "V09: upto must be >= 3")
    T = PROTO["series_T_K"]
    need(upto <= T - 1, "V09: upto too large")
    k, ki, eta = X("k"), X("k", -1), X("eta")
    sub = psc(pmul(k, eta, eta), -1)
    N = [[Ser({p: psubs(cf, "a1", sub) for p, cf in comp["sqrt"][i][j].d.items()}, T + 2)
          for j in range(3)] for i in range(3)]
    one = Ser({0: C_(1)}, T)
    h0 = Ser({1: eta}, T)
    inv_h1 = smul(Ser({-1: X("eta", -1)}, T + 1), binom_ser(Fraction(1, 2), 2, T + 1))
    S = [[N[0][0], smul(N[0][1], h0)],
         [smul(N[1][0], inv_h1), smul(smul(N[1][1], h0), inv_h1)]]
    c_true = padd(C_(Fraction(1, 2)), pmul(X("b1"), ki), pmul(eta, eta, ki))
    need(peq(cK, c_true), "V09: c = 1/2 + b1/k + eta^2/k")
    kp0 = Ser({1: psc(pmul(cK, X("eta", -1)), Fraction(-1, 4))}, T)
    kp1 = smul(kp0, binom_ser(Fraction(-1, 2), 2, T))
    Kp1 = [[one, kp1], [kp1, one]]
    x = smul(kp0, kp0)
    inv = one
    pw = one
    for _ in range(T):
        pw = smul(pw, x)
        inv = sadd(inv, pw)
    Ki0 = [[inv, sneg(smul(kp0, inv))], [sneg(smul(kp0, inv)), inv]]
    Z = ser_matmul(Kp1, ser_matmul(S, Ki0))
    zc = jlist(kt["Z"], "k_transform.Z")
    need(len(zc) == 2 and all(type(r) is list and len(r) == 2 for r in zc), "V09: Z shape")
    for i in range(2):
        for j in range(2):
            co = {}
            for pc in jlist(zc[i][j], "Z"):
                jlist(pc, "Z")
                need(len(pc) == 2, "V09: pair")
                p = jint(pc[0], "Z")
                need(0 <= p < upto and p not in co, "V09: power")
                co[p] = load_poly(pc[1], "Z")
                need(not pzero(co[p]), "V09: zero listed")
            ent = Z[i][j]
            need(ent.T >= upto, "V09: truncation")
            for p in range(min(0, ent.val()), upto):
                need(peq(ent.coef(p), co.get(p, {})), "V09: Z[%d][%d] eps^%d" % (i, j, p))
    # the claimed shape: diag 1 + (c/2) eps^2, off-diagonal +- eta eps
    shape = [[{0: C_(1), 2: psc(cK, Fraction(1, 2))}, {1: eta}], [{1: pneg(eta)}, {0: C_(1), 2: psc(cK, Fraction(1, 2))}]]
    for i in range(2):
        for j in range(2):
            for p in range(0, 3):
                need(peq(Z[i][j].coef(p), shape[i][j].get(p, {})), "V09: averaged shape")
    record("V09", "K-transform: Z = (1 + c eps^2/2) I + eta eps J + O(eps^3), c = 1/2 + b1/k + eta^2/k")
    return cK


# ---------------------------------------------------------------- V10: gap exponents at a = 1 (R10)
def check_V10(c, comp, cK):
    g = obj(c["gaps"], ["euler_slow", "euler_fast", "euler_gap", "sqrt_slow", "sqrt_fast", "sqrt_gap"], "gaps")
    vals = {key: load_poly(g[key], "gaps." + key) for key in g}
    b1, eta = X("b1"), X("eta")
    # Euler: slow exponent Re(gamma) = tr(M_s)/2 = (1 + b1/k)/2 at k = 2
    slow_e = peval_num(psc(padd(C_(1), pmul(b1, X("k", -1))), Fraction(1, 2)), "k", 2)
    fast_ser = smul(sneg(comp["euler"][2][2]), binom_ser(Fraction(1, 2), 1, 3))
    need(peq(peval_num(fast_ser.coef(0), "k", 2), C_(1)), "V10: |rho| -> 1 at k=2 (Euler)")
    fast_e = peval_num(fast_ser.coef(1), "k", 2)
    need(peq(vals["euler_slow"], slow_e) and peq(vals["euler_fast"], fast_e), "V10: Euler exponents")
    need(peq(vals["euler_gap"], psub(slow_e, fast_e)), "V10: Euler gap")
    need(peq(vals["euler_gap"], psc(b1, Fraction(-1, 4))), "V10: Euler gap = -p1/4")
    # sqrt: |lambda|^2 = (1 + c eps^2/2)^2 + eta^2 eps^2 ; exponent = eps^2-coefficient / 2
    slow_s = peval_num(psc(padd(cK, pmul(eta, eta)), Fraction(1, 2)), "k", 2)
    Nss = Ser({p: psubs(cf, "a1", psc(pmul(X("k"), eta, eta), -1)) for p, cf in comp["sqrt"][2][2].d.items()}, 5)
    fs = smul(sneg(Nss), binom_ser(Fraction(1, 4), 2, 5))
    need(peq(peval_num(fs.coef(0), "k", 2), C_(1)) and pzero(peval_num(fs.coef(1), "k", 2)), "V10: |rho| -> 1 (sqrt)")
    fast_s = peval_num(fs.coef(2), "k", 2)
    need(peq(vals["sqrt_slow"], slow_s) and peq(vals["sqrt_fast"], fast_s), "V10: sqrt exponents")
    need(peq(vals["sqrt_gap"], psub(slow_s, fast_s)), "V10: sqrt gap")
    need(peq(vals["sqrt_gap"], padd(psc(b1, Fraction(-1, 4)), psc(pmul(eta, eta), Fraction(1, 4)))),
         "V10: sqrt gap = -p1/4 + kappa/8 (kappa = 2 eta^2)")
    record("V10", "a=1 gaps: Euler -p1/4 (m=1/2), sqrt -p1/4+kappa/8 (m=1/4); both > 1/2 when p1 < -2")


# ---------------------------------------------------------------- V11: Lemma Qinf arithmetic (R11)
def check_V11():
    L, F0, F1, F2 = X("ll"), X("F0"), X("F1"), X("F2")
    F3 = padd(F2, F1, pneg(pmul(L, F0)))
    F4 = padd(F3, F2, pneg(pmul(L, F1)))
    F5 = padd(F4, F3, pneg(pmul(L, F2)))
    rhs = padd(pneg(pmul(padd(L, C_(-3)), F2)), pneg(pmul(padd(L, C_(-2)), F1)), psc(pmul(L, F0), -2))
    need(peq(F5, rhs), "V11: majorant identity F5 = -(L-3)F2-(L-2)F1-2L F0")
    need(peq(psubs(F5, "ll", C_(3)), padd(pneg(F1), psc(F0, -6))), "V11: value at L = 3")
    record("V11", "Lemma Qinf majorant: F5 = -(L-3)F2-(L-2)F1-2L F0 < 0 for L >= 3, F0,F1,F2 > 0")


# =====================================================================  witnesses
def u_shift(a, N):
    """coefficients of a(N + m) as a polynomial in m."""
    out = []
    for c in reversed(a):
        out = u_add(u_mul(out, [Fraction(N), Fraction(1)]), [c]) if out else [c]
    return u_trim(out)


def nonneg_from(r, N):
    """exact certificate that r(n) >= 0 for all integers n >= N: after x = N + m both the
    numerator and the denominator have all coefficients of one common sign."""
    num, den = u_shift(r[0], N), u_shift(r[1], N)
    if not num:
        return True
    sd = 1 if den[-1] > 0 else -1
    if not all(c * sd > 0 or c == 0 for c in den) or den[0] == 0:
        return False
    return all(c * sd >= 0 for c in num)


def load_rf(x, where):
    obj(x, ["num", "den"], where)
    return (load_upoly(x["num"], where + ".num"), load_upoly(x["den"], where + ".den"))


def laur_list(lr, J):
    """Laurent dict -> (top, [coef_top, coef_top-1, ..., coef_-J])"""
    top = max(e for e in lr)
    return top, [lr.get(e, Fraction(0)) for e in range(top, -J - 1, -1)]


def hyp_case(p):
    """classify P from its Laurent coefficients p[e] (dict); Conjecture 3.3 hypothesis."""
    need(max(e for e in p if p[e] != 0) <= 0 if any(p[e] != 0 for e in p) else True, "P must be bounded")
    p0, p1, p2 = p.get(0, 0), p.get(-1, 0), p.get(-2, 0)
    if Fraction(-1, 3) < p0 < 1 or (p0 == 1 and p1 < -2):
        return "II-1"
    if p0 == Fraction(-1, 3) and p1 > 0:
        return "II-2"
    if p0 == Fraction(-1, 3) and p1 == 0 and p2 >= Fraction(-1, 9):
        return "II-3"
    raise Reject("P outside the hypothesis of Conjecture 3.3")


def sign_C_plus_2t3(C, s):
    """sign of C + 2 t^3 with t = sqrt(s/3) >= 0, decided exactly."""
    t6 = (s * Fraction(1, 3)) ** 3
    if C >= 0:
        return 1 if (C > 0 or t6 > 0) else 0
    d = C * C - 4 * t6
    return -1 if d > 0 else (0 if d == 0 else 1)


WIT_KEYS = ["id", "case", "verdict", "order", "regime", "s", "P", "Q", "plaurent", "qlaurent", "data"]
REG_DATA = {
    "euler3": ["s", "alpha3", "C", "disc", "Phi"],
    "hold3": ["alpha3", "C"],
    "cube": ["e", "QmR_lead", "A_lead", "B_lead", "B_order"],
    "poinc": ["q0", "r0", "chi_m_p0"],
    "qinf": ["N", "L"],
    "ii1e": ["a", "k", "r0", "b", "q2_plus_b", "alpha2", "beta1", "disc"],
    "ii1r": ["a", "k", "r0", "alpha1", "kappa"],
}


def check_witness(w, where):
    obj(w, WIT_KEYS, where)
    wid = jstr(w["id"], where)
    case = jstr(w["case"], where)
    verdict = jstr(w["verdict"], where)
    need(verdict in ("fails", "holds"), "%s: verdict" % where)
    regime = jstr(w["regime"], where)
    need(regime in REG_DATA, "%s: regime" % where)
    Prf, Qrf = load_rf(w["P"], where + ".P"), load_rf(w["Q"], where + ".Q")
    for nm, r in (("P", Prf), ("Q", Qrf)):
        need(no_root_in_N(r[1]), "%s: %s has a pole in N" % (where, nm))
    need(no_root_in_N(Qrf[0]), "%s: Q vanishes on N" % where)
    J = 4
    pl, ql = laurent_inf(Prf, J), laurent_inf(Qrf, J)
    for nm, lr, key in (("P", pl, "plaurent"), ("Q", ql, "qlaurent")):
        cl = obj(w[key], ["top", "coeffs"], where + "." + key)
        top, lst = laur_list(lr, J)
        need(jint(cl["top"], where) == top, "%s: %s Laurent top exponent" % (where, nm))
        cc = [rat(v, where) for v in jlist(cl["coeffs"], where)]
        need(cc == lst, "%s: %s Laurent coefficients" % (where, nm))
    pc = hyp_case(pl)
    need(pc == case, "%s: case %s != computed %s" % (where, case, pc))
    p = {e: pl.get(e, Fraction(0)) for e in range(-J, 1)}
    qtop = max(e for e in ql if ql[e] != 0)
    q = lambda e: ql.get(e, Fraction(0))
    # ---------------- Hagihara threshold R_P (rational part) and the failure order
    if case == "II-1":
        s = rat(w["s"], where + ".s")
        need(s > 0 and s * s == 1 + 3 * p[0], "%s: s^2 = 1+3p0, s>0" % where)
        a = (1 + s) * Fraction(1, 3)
        r0 = a ** 3 - a ** 2 - p[0] * a
        b_hag = p[-2] * a + (a + p[0] + p[-1]) ** 2 * rinv(4 * s)
        R = {0: r0, -1: -p[-1] * a, -2: -b_hag}
        d = 3
        order = None
        for e in range(max(qtop, 0), -d, -1):
            diff = q(e) - R.get(e, 0)
            if diff != 0:
                order = e if diff < 0 else "holds"
                break
    else:
        need(w["s"] is None, "%s: s must be null outside II-1" % where)
        if case == "II-2":
            R = {0: Fraction(1, 27), -1: -p[-1] * Fraction(1, 3)}
            d = 2
        else:
            R = {0: Fraction(1, 27), -1: Fraction(0), -2: -p[-2] * Fraction(1, 3)}
            d = 4
        order = None
        last = -2 if case == "II-3" else -1
        for e in range(max(qtop, 0), last - 1, -1):
            diff = q(e) - R.get(e, 0)
            if diff != 0:
                order = e if diff < 0 else "holds"
                break
        if order is None and case == "II-3":
            alpha3 = 9 * p[-3] + 27 * q(-3)
            sgn = sign_C_plus_2t3(9 * p[-2] + alpha3, 1 + 9 * p[-2])
            order = -3 if sgn < 0 else "holds"
        if order is None:
            order = "holds"
    if order == "holds":
        need(verdict == "holds" and w["order"] is None, "%s: computed verdict holds" % where)
    else:
        need(verdict == "fails" and jint(w["order"], where + ".order") == order, "%s: computed failure order %s" % (where, order))
    # W14 must exercise exact contact, even if other controls are replaced.
    if wid == "W14":
        need(case == "II-3" and order == "holds" and qtop == 0 and
             q(0) == Fraction(1, 27) and q(-1) == 0 and q(-2) == Fraction(-2, 27) and
             p[-2] == Fraction(2, 9) and p[-3] == Fraction(-4, 3) and
             q(-3) == Fraction(8, 27) and q(-4) == Fraction(-2, 3),
             "%s: W14 boundary coefficients" % where)
        need(sign_C_plus_2t3(9 * (p[-2] + p[-3]) + 27 * q(-3), 3) == 0,
             "%s: W14 requires equality" % where)
    # ---------------- regime selection
    if order == "holds":
        want = "hold3"
        need(case == "II-3", "%s: only II-3 controls are certified" % where)
    elif order >= 1:
        want = "qinf"
    elif order == 0:
        want = "poinc"
    elif case == "II-1":
        want = "ii1r" if order == -1 else "ii1e"
    elif order == -3:
        want = "euler3"
    else:
        want = "cube"
    need(regime == want, "%s: regime %s != %s" % (where, regime, want))
    keys = list(REG_DATA[regime])
    if regime in ("ii1e", "ii1r") and w["s"] == "2":
        keys.append("gap")
    D = obj(w["data"], keys, where + ".data")
    def R_(key):
        return rat(D[key], where + ".data." + key)
    if regime in ("euler3", "hold3"):
        alpha3 = 9 * p[-3] + 27 * q(-3)
        Cc = 9 * p[-2] + alpha3
        need(R_("alpha3") == alpha3 and R_("C") == Cc, "%s: alpha3 / C" % where)
        need(q(-2) == -p[-2] * Fraction(1, 3), "%s: Euler regime needs q2 = -p2/3" % where)
        if regime == "euler3":
            s = 1 + 9 * p[-2]
            need(R_("s") == s, "%s: s" % where)
            need(R_("disc") == 4 * s ** 3 - 27 * Cc * Cc, "%s: disc" % where)
            need(Cc < 0 and 27 * Cc * Cc > 4 * s ** 3, "%s: failure certificate C<0, 27C^2>4s^3" % where)
            Phi = [rat(v, where) for v in jlist(D["Phi"], where)]
            need(Phi == [-alpha3, 2 - 9 * p[-2], Fraction(-3), Fraction(1)], "%s: Phi coefficients" % where)
        else:
            need(sign_C_plus_2t3(Cc, 1 + 9 * p[-2]) >= 0, "%s: control must satisfy C+2t^3>=0" % where)
    elif regime == "cube":
        e = jint(D["e"], where)
        need(e == order and e in (-1, -2), "%s: e" % where)
        R_full = dict(R)
        lead = q(e) - R_full.get(e, 0)
        need(R_("QmR_lead") == lead and lead < 0, "%s: Q - R_P leading" % where)
        Arf = rf_add(rf_add(rf_sc(Prf, 9), rf_sc(Qrf, 27)), rf_const(2))
        Brf = rf_add(rf_sc(Prf, 9), rf_const(3))
        eA, cA = leading(laurent_inf(Arf, 6))
        eB, cB = leading(laurent_inf(Brf, 6))
        need(eA == e and cA == 27 * lead and R_("A_lead") == cA, "%s: A leading" % where)
        need(R_("B_lead") == cB and jint(D["B_order"], where) == eB, "%s: B leading" % where)
        need(3 * eB < 2 * e, "%s: B = o(h^2) needs 3 ord(B) < 2e" % where)
    elif regime == "poinc":
        r0 = (Fraction(1, 27) if case != "II-1" else
              ((1 + rat(w["s"], where)) * Fraction(1, 3)) ** 3 - ((1 + rat(w["s"], where)) * Fraction(1, 3)) ** 2
              - p[0] * (1 + rat(w["s"], where)) * Fraction(1, 3))
        need(R_("q0") == q(0) and R_("r0") == r0 and q(0) < r0, "%s: q0 < r0" % where)
        chi = -p[0] ** 3 - q(0)
        need(R_("chi_m_p0") == chi and chi > 0, "%s: chi(-p0) > 0" % where)
        need((-p[0]) ** 3 - (-p[0]) ** 2 - p[0] * (-p[0]) - q(0) == chi, "%s: chi(-p0) direct" % where)
    elif regime == "qinf":
        N = jint(D["N"], where)
        L = jint(D["L"], where)
        need(N >= 0 and L >= 3, "%s: N, L" % where)
        need(nonneg_from(rf_add(rf_sc(Qrf, -1), rf_const(-L)), N), "%s: Q <= -L from N" % where)
        need(nonneg_from(rf_add(rf_const(1), rf_sc(Prf, -1)), N), "%s: P <= 1 from N" % where)
        need(nonneg_from(rf_add(rf_const(1), Prf), N), "%s: P >= -1 from N" % where)
        if N > 0:   # N is pinned as the least integer from which the three bounds hold
            m = Fraction(N - 1)
            Pm = u_eval(Prf[0], m) * rinv(u_eval(Prf[1], m))
            Qm = u_eval(Qrf[0], m) * rinv(u_eval(Qrf[1], m))
            need(not (Qm <= -L and -1 <= Pm <= 1), "%s: N is not minimal" % where)
    else:
        s = rat(w["s"], where)
        a = (1 + s) * Fraction(1, 3)
        k = 3 - rinv(a)
        r0 = a ** 3 - a ** 2 - p[0] * a
        need(R_("a") == a and R_("k") == k and R_("r0") == r0, "%s: a, k, r0" % where)
        need(q(0) == r0, "%s: q0 = r0" % where)
        if regime == "ii1r":
            alpha1 = (p[-1] * a + q(-1)) * rinv(a ** 3)
            need(R_("alpha1") == alpha1 and alpha1 < 0 and R_("kappa") == -alpha1, "%s: alpha1 < 0" % where)
            if s == 2:
                need(p[-1] < -2 and R_("gap") == -p[-1] * Fraction(1, 4) - alpha1 * Fraction(1, 8)
                     and R_("gap") > 0, "%s: a=1 sqrt gap" % where)
        else:
            need(q(-1) == -p[-1] * a, "%s: q1 = -p1 a" % where)
            b = b_hag
            alpha2 = (p[-2] * a + q(-2)) * rinv(a ** 3)
            beta1 = p[-1] * rinv(a * a)
            disc = (k + beta1) ** 2 + 4 * k * alpha2
            need(R_("b") == b and R_("q2_plus_b") == q(-2) + b and q(-2) + b < 0, "%s: q2 + b < 0" % where)
            need(R_("alpha2") == alpha2 and R_("beta1") == beta1 and R_("disc") == disc, "%s: alpha2, beta1, disc" % where)
            need(disc == 4 * s * (q(-2) + b) * rinv(a ** 4) and disc < 0, "%s: disc identity / sign" % where)
            if s == 2:
                need(p[-1] < -2 and R_("gap") == -p[-1] * Fraction(1, 4) and R_("gap") > 0, "%s: a=1 Euler gap" % where)
    return wid, Prf, Qrf


SIGN_SELFTEST = (  # (C, s, sign of C + 2t^3 with s = 3t^2): exact boundary cases t = 0, 1/3, 1
    (Fraction(-2), Fraction(3), 0), (Fraction(-2), Fraction(2), -1), (Fraction(-2), Fraction(4), 1),
    (Fraction(-1), Fraction(0), -1), (Fraction(0), Fraction(0), 0), (Fraction(1), Fraction(0), 1),
    (Fraction(-2, 27), Fraction(1, 3), 0), (Fraction(-3, 27), Fraction(1, 3), -1), (Fraction(0), Fraction(3), 1))


def check_V12(c):
    for Cs, ss, sg in SIGN_SELFTEST:
        need(sign_C_plus_2t3(Cs, ss) == sg, "V12: threshold sign self-test at C=%s, s=%s" % (Cs, ss))
    ws = jlist(c["witnesses"], "witnesses")
    ids = []
    rfs = {}
    for i, w in enumerate(ws):
        wid, Prf, Qrf = check_witness(w, "witnesses[%d]" % i)
        need(wid not in rfs, "V12: duplicate witness id")
        ids.append(wid)
        rfs[wid] = (Prf, Qrf)
    need(ids == MANIFEST["witnesses"], "V12: witness list != manifest")
    record("V12", "%d exact rational witnesses: poles/zeros on N, Laurent data, case, verdict, regime data" % len(ids))
    return rfs


# ---------------------------------------------------------------- V13: exact orbits + Casoratian
def orbit(Prf, Qrf, init, nmax):
    f = list(init)
    while len(f) < nmax + 3:
        n = len(f) - 3
        Pn = u_eval(Prf[0], Fraction(n)) * rinv(u_eval(Prf[1], Fraction(n)))
        Qn = u_eval(Qrf[0], Fraction(n)) * rinv(u_eval(Qrf[1], Fraction(n)))
        f.append(f[-1] + Pn * f[-2] + Qn * f[-3])
    return f


def check_V13(c, rfs):
    obs = jlist(c["orbits"], "orbits")
    ids = []
    total = 0
    for i, o in enumerate(obs):
        where = "orbits[%d]" % i
        obj(o, ["id", "witness", "init", "nmax", "sign_changes", "zeros", "casoratian_checked"], where)
        ids.append(jstr(o["id"], where))
        wid = jstr(o["witness"], where)
        need(wid in rfs, "%s: unknown witness" % where)
        init = [rat(v, where) for v in jlist(o["init"], where)]
        need(len(init) == 3 and any(v != 0 for v in init), "%s: init" % where)
        nmax = jint(o["nmax"], where)
        need(nmax == PROTO["orbit_nmax"], "%s: nmax must equal protocol" % where)
        Prf, Qrf = rfs[wid]
        f = orbit(Prf, Qrf, init, nmax)
        sc = [n for n in range(1, nmax) if f[n - 1] * f[n] < 0]
        zs = [n for n in range(0, nmax) if f[n] == 0]
        need([jint(v, where) for v in jlist(o["sign_changes"], where)] == sc, "%s: sign changes" % where)
        need([jint(v, where) for v in jlist(o["zeros"], where)] == zs, "%s: zeros" % where)
        total += len(sc)
        # Casoratian of the three unit-vector solutions: W(n+1) = Q(n) W(n), W(0) = 1
        cm = jint(o["casoratian_checked"], where)
        need(cm == nmax, "%s: casoratian range" % where)
        U = [orbit(Prf, Qrf, [Fraction(int(i == j)) for j in range(3)], nmax) for i in range(3)]
        W = None
        for n in range(0, nmax + 1):
            M = [[PC(U[i][n + j]) for j in range(3)] for i in range(3)]
            dv = det3(M).get((), Fraction(0))
            if n == 0:
                need(dv == 1, "%s: W(0)" % where)
            else:
                Qn = u_eval(Qrf[0], Fraction(n - 1)) * rinv(u_eval(Qrf[1], Fraction(n - 1)))
                need(dv == Qn * W, "%s: Casoratian recursion at n=%d" % (where, n))
            W = dv
    need(ids == MANIFEST["orbits"], "V13: orbit list != manifest")
    record("V13", "exact orbits (illustrative, n<%d): %d sign changes total; Casoratian W(n+1)=Q(n)W(n) exact"
           % (PROTO["orbit_nmax"], total))


# =====================================================================  main
def check_V00(c):
    obj(c, ["format", "manifest", "statements", "protocol", "series_claims", "k_transform", "gaps",
            "witnesses", "orbits"], "certificate")
    need(c["format"] == FORMAT, "V00: format")
    m = obj(c["manifest"], ["checks", "witnesses", "orbits"], "manifest")
    for key in ("checks", "witnesses", "orbits"):
        need([jstr(v, "manifest") for v in jlist(m[key], "manifest")] == MANIFEST[key], "V00: manifest %s" % key)
    st = obj(c["statements"], list(STATEMENTS), "statements")
    for key in STATEMENTS:
        need(jstr(st[key], "statements") == STATEMENTS[key], "V00: statement %s differs from pinned text" % key)
    pr = obj(c["protocol"], list(PROTO), "protocol")
    for key in PROTO:
        need(jint(pr[key], "protocol") == PROTO[key], "V00: protocol %s" % key)
    record("V00", "format, pinned MANIFEST (14 checks, 16 witnesses, 4 orbits), pinned STATEMENTS (%d), protocol"
           % len(STATEMENTS))


def main(argv):
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.abspath(__file__), "r", encoding="utf-8") as fh:
        self_audit(fh.read())
    need(len(argv) <= 2, "usage: verify_conj33_complete.py [certificate.json]")
    path = argv[1] if len(argv) > 1 else os.path.join(here, "cert", "conj33_certificate.json")
    c = read_cert(path)
    check_V00(c)
    check_V01()
    check_V02()
    check_V03()
    check_V04()
    check_V05()
    check_V06()
    check_V07()
    comp = check_V08(c)
    cK = check_V09(c, comp)
    check_V10(c, comp, cK)
    check_V11()
    rfs = check_V12(c)
    check_V13(c, rfs)
    for line in LOG:
        print(line)
    print("ACCEPT (%d checks)" % len(LOG))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv))
    except Reject as exc:
        print("REJECT: %s" % exc)
        sys.exit(1)
    except (OSError, ValueError, KeyError, IndexError, TypeError, ZeroDivisionError,
            RecursionError, AttributeError, OverflowError, MemoryError) as exc:
        print("REJECT: internal %s" % type(exc).__name__)
        sys.exit(1)
