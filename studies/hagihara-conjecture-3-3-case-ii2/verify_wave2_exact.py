#!/usr/bin/env python3
"""verify_wave2_exact.py -- trusted zero-float verifier for the case (II-2) certificate.

Target: Hagihara, arXiv:2611.10920v2, Conjecture 3.3 in case (II-2) (p0 = -1/3, p1 > 0),
via Theorem 1 of CONJECTURE_3_3_CASE_II2_REPORT.md.

Only int and fractions.Fraction are used.  No float, no '/' operator, no assert.
The script audits its own source (AST) before doing anything else.
Usage:  python3 -I -B verify_wave2_exact.py [path/to/wave2_certificate.json]
"""
import ast
import os
import re
import sys
from fractions import Fraction

ALLOWED_IMPORTS = {"ast", "os", "re", "sys", "fractions"}
BANNED_NAMES = {"float", "eval", "exec", "compile", "__import__", "complex", "input"}

PROTO = {
    "lemmaB_seed": 20261230, "tail_seed": 4242,
    "fixed_symbolic_depth": 6, "fixed_random_trials": 8, "fixed_random_depth": 60,
    "fixed_tail_trials": 8, "fixed_tail_depth": 50, "fixed_check_upto": 300,
    "fixed_renewal_depth": 40, "fixed_nmax": 300,
}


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
        if c == "-" or c.isdigit():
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
                break
            need(c == ",", "json: expected ',' in object")
        self.depth -= 1
        return out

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
                break
            need(c == ",", "json: expected ',' in array")
        self.depth -= 1
        return out

    def string(self):
        self.i += 1
        buf = []
        while True:
            need(self.i < len(self.s), "json: unterminated string")
            c = self.s[self.i]
            if c == '"':
                self.i += 1
                break
            need(ord(c) >= 0x20, "json: control character in string")
            need(not (0xD800 <= ord(c) <= 0xDFFF), "json: raw surrogate")
            if c == "\\":
                self.i += 1
                e = self.peek()
                simple = {'"': '"', "\\": "\\", "/": "/", "b": "\b", "f": "\f",
                          "n": "\n", "r": "\r", "t": "\t"}
                if e in simple:
                    buf.append(simple[e])
                    self.i += 1
                elif e == "u":
                    cp = self.hex4()
                    if 0xD800 <= cp <= 0xDBFF:
                        need(self.s.startswith("\\u", self.i), "json: unpaired high surrogate")
                        self.i += 1
                        lo = self.hex4()
                        need(0xDC00 <= lo <= 0xDFFF, "json: bad low surrogate")
                        cp = 0x10000 + ((cp - 0xD800) << 10) + (lo - 0xDC00)
                    else:
                        need(not (0xDC00 <= cp <= 0xDFFF), "json: unpaired low surrogate")
                    buf.append(chr(cp))
                else:
                    raise Reject("json: bad escape")
            else:
                buf.append(c)
                self.i += 1
        return "".join(buf)

    def hex4(self):
        self.i += 1
        h = self.s[self.i:self.i + 4]
        need(re.fullmatch(r"[0-9a-fA-F]{4}", h) is not None, "json: bad \\u escape")
        self.i += 4
        return int(h, 16)

    def number(self):
        j = self.i
        if self.s[j] == "-":
            j += 1
        while j < len(self.s) and self.s[j].isdigit():
            j += 1
        tok = self.s[self.i:j]
        need(re.fullmatch(_INT_RE, tok) is not None, "json: bad integer %r" % tok)
        need(tok != "-0", "json: -0 forbidden")
        need(not (j < len(self.s) and self.s[j] in ".eE"), "json: non-integer number")
        self.i = j
        need(len(tok) <= 64, 'json: integer too long')
        return int(tok)


def strict_json(text):
    need(isinstance(text, str), "json: text must be str")
    p = _Parser(text)
    v = p.value()
    p.ws()
    need(p.i == len(text), "json: trailing data")
    return v


# =====================================================================  typed access
def obj(x, keys, where):
    need(type(x) is dict, "%s: expected object" % where)
    need(set(x.keys()) == set(keys), "%s: keys %s != %s" % (where, sorted(x.keys()), sorted(keys)))
    return x


def jint(x, where):
    need(type(x) is int, "%s: expected int (bool not allowed)" % where)
    return x


def jstr(x, where):
    need(type(x) is str, "%s: expected string" % where)
    return x


def jbool(x, where):
    need(type(x) is bool, "%s: expected bool" % where)
    return x


def jlist(x, where):
    need(type(x) is list, "%s: expected list" % where)
    return x


_RAT_RE = r"-?(0|[1-9][0-9]*)(/[1-9][0-9]*)?"


def rat(x, where):
    s = jstr(x, where)
    need(len(s) <= 128, "rational too long")
    need(re.fullmatch(_RAT_RE, s) is not None, "%s: bad rational %r" % (where, s))
    need(s != "-0" and not s.startswith("-0/"), "%s: negative zero" % where)
    if "/" in s:
        a, b = s.split("/")
        num, den = int(a), int(b)
        need(den > 1, "%s: denominator must be > 1" % where)
        q = Fraction(num, den)
        need(q.denominator == den and q.numerator == num, "%s: not in lowest terms" % where)
        need(num != 0, "%s: zero with denominator" % where)
        return q
    return Fraction(int(s))


# =====================================================================  polynomials
class Poly:
    __slots__ = ("nv", "t", "_int")

    def __init__(self, nv, terms=None):
        self.nv = nv
        self._int = None
        self.t = {}
        if terms:
            for k, v in terms.items():
                if v != 0:
                    self.t[k] = Fraction(v)

    @staticmethod
    def const(nv, c):
        return Poly(nv, {(0,) * nv: Fraction(c)})

    @staticmethod
    def var(nv, i):
        e = [0] * nv
        e[i] = 1
        return Poly(nv, {tuple(e): Fraction(1)})

    def __add__(self, o):
        if not isinstance(o, Poly):
            o = Poly.const(self.nv, o)
        need(o.nv == self.nv, "poly arity mismatch")
        r = dict(self.t)
        for k, v in o.t.items():
            r[k] = r.get(k, Fraction(0)) + v
            if r[k] == 0:
                del r[k]
        return Poly(self.nv, r)

    __radd__ = __add__

    def __neg__(self):
        return Poly(self.nv, {k: -v for k, v in self.t.items()})

    def __sub__(self, o):
        if not isinstance(o, Poly):
            o = Poly.const(self.nv, o)
        return self + (-o)

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, o):
        if not isinstance(o, Poly):
            o = Fraction(o)
            return Poly(self.nv, {k: v * o for k, v in self.t.items()})
        need(o.nv == self.nv, "poly arity mismatch")
        r = {}
        for k1, v1 in self.t.items():
            for k2, v2 in o.t.items():
                k = tuple(a + b for a, b in zip(k1, k2))
                r[k] = r.get(k, Fraction(0)) + v1 * v2
        return Poly(self.nv, r)

    __rmul__ = __mul__

    def iszero(self):
        return not self.t

    def eq(self, o):
        return (self - o).iszero()

    def evaluate(self, vals):
        need(len(vals) == self.nv, "poly eval arity")
        s = Fraction(0)
        for k, v in self.t.items():
            term = v
            for x, e in zip(vals, k):
                term = term * Fraction(x) ** e
            s += term
        return s

    def ieval(self, ints):
        """exact value at integer arguments (fast path, integer arithmetic only)"""
        need(len(ints) == self.nv and all(type(v) is int for v in ints), "ieval: int args")
        if self._int is None:
            L = 1
            for v in self.t.values():
                L = L * v.denominator // _gcd(L, v.denominator)
            self._int = (L, [(k, int(v * L)) for k, v in self.t.items()])
        L, terms = self._int
        s = 0
        for k, c in terms:
            term = c
            for x, e in zip(ints, k):
                if e:
                    term *= x ** e
            s += term
        return Fraction(s, L)

    def lin_eval(self, ints, lins):
        """value at (ints..., lins...) where the polynomial is affine in the trailing variables"""
        ni, nl = len(ints), len(lins)
        need(ni + nl == self.nv, "lin_eval arity")
        need(all(sum(k[ni:]) <= 1 for k in self.t), "lin_eval: not affine in trailing variables")
        z = [0] * nl
        val = self.ieval(list(ints) + z)
        for j in range(nl):
            ej = list(z)
            ej[j] = 1
            val += (self.ieval(list(ints) + ej) - self.ieval(list(ints) + z)) * Fraction(lins[j])
        return val

    def deg(self, i):
        return max((k[i] for k in self.t), default=-1)


def load_poly(x, vars_expected, where):
    x = obj(x, ["vars", "terms"], where)
    vs = jlist(x["vars"], where + ".vars")
    need([jstr(v, where) for v in vs] == list(vars_expected),
         "%s: vars %s != %s" % (where, vs, vars_expected))
    nv = len(vars_expected)
    terms = {}
    prev = None
    for idx, tm in enumerate(jlist(x["terms"], where + ".terms")):
        tm = jlist(tm, where)
        need(len(tm) == 2, "%s: term shape" % where)
        ex = jlist(tm[0], where)
        need(len(ex) == nv, "%s: exponent arity" % where)
        e = tuple(jint(v, where) for v in ex)
        need(all(0 <= v <= 4 for v in e), "%s: exponent out of range" % where)
        need(e not in terms, "%s: duplicate monomial" % where)
        need(prev is None or e < prev, "%s: terms not strictly descending" % where)
        prev = e
        c = rat(tm[1], where)
        need(c != 0, "%s: zero coefficient stored" % where)
        terms[e] = c
    return Poly(nv, terms)


# univariate helpers (ascending coefficient lists of Fractions)
def u_trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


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


def u_shift(a, s):
    """coefficients of a(x + s)"""
    r = []
    pw = [Fraction(1)]
    for c in a:
        r = u_add(r, u_sc(pw, c))
        pw = u_mul(pw, [Fraction(s), Fraction(1)])
    return r


def u_eval(a, x):
    s = Fraction(0)
    for c in reversed(a):
        s = s * x + c
    return s


def u_integer_roots(a):
    """all integer roots of a nonzero polynomial with rational coefficients"""
    a = u_trim(a)
    need(a, "integer_roots: zero polynomial")
    L = 1
    for c in a:
        L = L * c.denominator // _gcd(L, c.denominator)
    z = [int(c * L) for c in a]
    roots = set()
    k = 0
    while z[k] == 0:
        k += 1
    if k > 0:
        roots.add(0)
    c0 = abs(z[k])
    for d in range(1, c0 + 1):
        if c0 % d == 0:
            for r in (d, -d):
                if u_eval([Fraction(v) for v in z], Fraction(r)) == 0:
                    roots.add(r)
    return roots


def _gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


def load_ratfun(x, where):
    x = obj(x, ["num", "den"], where)
    num = [rat(v, where) for v in jlist(x["num"], where + ".num")]
    den = [rat(v, where) for v in jlist(x["den"], where + ".den")]
    need(num == u_trim(num) and den == u_trim(den), "%s: trailing zero coefficient" % where)
    need(len(den) > 0, "%s: zero denominator" % where)
    need(max(len(num), len(den)) <= 4 and len(u_gcd(num, den)) == 1,
         "%s: expected reduced example of degree at most three" % where)
    return (num, den)


def rf_eq(r1, r2):
    return u_add(u_mul(r1[0], r2[1]), u_sc(u_mul(r2[0], r1[1]), -1)) == []


def rf_add(r1, r2):
    return (u_add(u_mul(r1[0], r2[1]), u_mul(r2[0], r1[1])), u_mul(r1[1], r2[1]))


def rf_sc(r, c):
    return (u_sc(r[0], c), r[1])


def rf_mul(r1, r2):
    return (u_mul(r1[0], r2[0]), u_mul(r1[1], r2[1]))


def rf_const(c):
    return ([Fraction(c)] if c != 0 else [], [Fraction(1)])


def rf_shift(r, s):
    return (u_shift(r[0], s), u_shift(r[1], s))


def rf_limit_times_xk(r, k):
    """lim_{x->inf} x^k r(x); must exist and be finite"""
    num, den = r
    if not num:
        return Fraction(0)
    dn, dd = len(num) - 1 + k, len(den) - 1
    need(dn <= dd, "limit is infinite")
    if dn < dd:
        return Fraction(0)
    return num[-1] * inv(den[-1])


def rf_eval(r, n):
    d = u_eval(r[1], Fraction(n))
    need(d != 0, "pole at %s" % n)
    return u_eval(r[0], Fraction(n)) * inv(d)


def u_divmod(a, b):
    a, b = u_trim(a), u_trim(b)
    need(b, "u_divmod by zero")
    q = [Fraction(0)] * max(len(a) - len(b) + 1, 1)
    r = list(a)
    lb = inv(b[-1])
    while len(r) >= len(b) and r:
        c = r[-1] * lb
        sh = len(r) - len(b)
        q[sh] = c
        for i, v in enumerate(b):
            r[sh + i] -= c * v
        r = u_trim(r)
    return u_trim(q), r


def u_gcd(a, b):
    a, b = u_trim(a), u_trim(b)
    while b:
        a, b = b, u_divmod(a, b)[1]
    need(a, "u_gcd of zeros")
    return u_sc(a, inv(a[-1]))


def rf_reduce(r):
    """lowest terms, denominator monic"""
    num, den = u_trim(r[0]), u_trim(r[1])
    need(den, "rf_reduce: zero denominator")
    if not num:
        return ([], [Fraction(1)])
    g = u_gcd(num, den)
    num, rn = u_divmod(num, g)
    den, rd = u_divmod(den, g)
    need(not rn and not rd, "rf_reduce: inexact division")
    lc = inv(den[-1])
    return (u_sc(num, lc), u_sc(den, lc))


def inv(q):
    q = Fraction(q)
    need(q != 0, "division by zero")
    return Fraction(q.denominator, q.numerator) if q > 0 else Fraction(-q.denominator, -q.numerator)


# =====================================================================  deterministic RNG
class LCG:
    def __init__(self, seed):
        self.x = seed % (1 << 61)

    def nxt(self):
        self.x = (self.x * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        return self.x >> 11

    def rat(self, lo, hi, den):
        span = (hi - lo) * den
        return Fraction(lo * den + self.nxt() % (span + 1), den)


# =====================================================================  checks
RESULTS = []


def record(cid, msg):
    RESULTS.append("%s PASS %s" % (cid, msg))


def check_operator(c):
    op = obj(c["operator"], ["g_scale", "A", "B", "a_plus_b"], "operator")
    s = jint(op["g_scale"], "g_scale")
    A = load_poly(op["A"], ["P", "Q"], "operator.A")
    B = load_poly(op["B"], ["P", "Q"], "operator.B")
    APB = load_poly(op["a_plus_b"], ["P", "Q"], "operator.a_plus_b")
    # Embed A, B in five variables P, Q, g0, g1, g2.
    nv = 5
    P, Q, g0, g1, g2 = (Poly.var(nv, i) for i in range(nv))

    def lift(p):
        r = Poly(nv)
        for k, v in p.t.items():
            r = r + Poly(nv, {(k[0], k[1], 0, 0, 0): v})
        return r
    A5, B5 = lift(A), lift(B)
    # f -> g transform: g(n+j) = s^(n+j) f(n+j); recurrence for f gives
    # g3 = s g2 + s^2 P g1 + s^3 Q g0
    g3 = s * g2 + (s * s) * (P * g1) + (s * s * s) * (Q * g0)
    lhs = g3 - 3 * g2 + 3 * g1 - g0
    rhs = A5 * g0 + B5 * (g1 - g0)
    need((lhs - rhs).iszero(), "R1: Delta^3 g = A g + B Delta g fails (or g_scale != 3)")
    # derived a+b = B - A  (since a_n = -A(n)+B(n)-B(n-1), b_n = B(n-1))
    need(APB.eq(B - A), "R1: a_plus_b != B - A")
    need(APB.eq(Poly.const(2, 1) - 27 * Poly.var(2, 1)), "R1: a_plus_b != 1 - 27Q")
    record("V02", "operator identity Delta^3 g = (9P+27Q+2) g + (9P+3) Delta g; g=3^n f; a_n+b_n=1-27Q(n)")
    # R2 : V identity, vars P Q Bp g0 g1 g2 (g3 eliminated)
    nv = 6
    P, Q, Bp, g0, g1, g2 = (Poly.var(nv, i) for i in range(nv))

    def lift6(p):
        r = Poly(nv)
        for k, v in p.t.items():
            r = r + Poly(nv, {(k[0], k[1], 0, 0, 0, 0): v})
        return r
    A6, B6 = lift6(A), lift6(B)
    g3 = 3 * g2 + 9 * (P * g1) + 27 * (Q * g0)
    V0 = g2 - 2 * g1 + g0 - Bp * g0
    V1 = g3 - 2 * g2 + g1 - B6 * g1
    a = -(A6 - B6 + Bp)
    need((V1 - V0 + a * g0).iszero(), "R2: Delta V = -a g fails")
    need((a + Bp).eq(lift6(APB)), "R2: a + b inconsistent")
    record("V03", "V(n)=D^2g(n)-B(n-1)g(n) satisfies Delta V(n) = -a_n g(n), a_n = 1-27Q(n)-B(n-1)")
    return A, B


def simulate(a, b, g1, D1, V1, length):
    g, D, V = [g1], [D1], [V1]
    for j in range(length):
        g.append(g[j] + D[j])
        D.append(D[j] + V[j] + b[j] * g[j])
        V.append(V[j] - a[j] * g[j])
    return g, D, V


_LB_MEMO = {}
_TAIL_MEMO = {}


def pkey(p):
    return (p.nv, tuple(sorted(p.t.items())))


def lemmaB_identities(kap, pp, sd, rt, rd, seed):
    try:
        # symbolic identity: indeterminates a_0..a_{d-1}, b_0..b_{d-1}, g1, D1, V1  (n1 = 0)
        d = sd + 2
        nv = 2 * d + 3
        av = [Poly.var(nv, i) for i in range(d)]
        bv = [Poly.var(nv, d + i) for i in range(d)]
        G1, DD1, VV1 = Poly.var(nv, 2 * d), Poly.var(nv, 2 * d + 1), Poly.var(nv, 2 * d + 2)
        g, D, V = simulate(av, bv, G1, DD1, VV1, d)
        for m in range(2, d + 1):
            acc = Poly(nv)
            # p(m) with n1 = 0: g1 + m D1 + V1 m(m-1)/2  (coefficients from the certificate's p)
            acc = acc + G1 * pp.evaluate([m, 0, 1, 0, 0]) + DD1 * (pp.evaluate([m, 0, 0, 1, 0])
                                                                  - pp.evaluate([m, 0, 0, 0, 0])) \
                + VV1 * (pp.evaluate([m, 0, 0, 0, 1]) - pp.evaluate([m, 0, 0, 0, 0]))
            for kk in range(0, m - 1):
                ka = kap.evaluate([m, kk, 1, 0]) - kap.evaluate([m, kk, 0, 0])
                kb = kap.evaluate([m, kk, 0, 1]) - kap.evaluate([m, kk, 0, 0])
                k0 = kap.evaluate([m, kk, 0, 0])
                acc = acc + (av[kk] * ka + bv[kk] * kb + k0) * g[kk]
            need((g[m] - acc).iszero(), "lemmaB: symbolic identity fails at n-n1=%d" % m)
        # random exact instances with general n1
        rng = LCG(seed)
        for _ in range(rt):
            n1v = 1 + rng.nxt() % 50
            a_ = [rng.rat(-3, 5, 7) for _ in range(rd)]
            b_ = [rng.rat(-2, 4, 5) for _ in range(rd)]
            gg, DD, VV = rng.rat(-9, 9, 11), rng.rat(-9, 9, 13), rng.rat(-9, 9, 3)
            g, D, V = simulate(a_, b_, gg, DD, VV, rd)
            for m in range(2, rd + 1):
                nn = n1v + m
                s = pp.lin_eval([nn, n1v], [gg, DD, VV])
                for j in range(0, m - 1):
                    s += kap.lin_eval([nn, n1v + j], [a_[j], b_[j]]) * g[j]
                need(s == g[m], "lemmaB: random identity fails")
    except Reject as ex:
        return str(ex)
    return "ok"


def check_lemmaB(c):
    L = obj(c["lemmaB"], ["kappa", "p", "symbolic_depth", "random_trials", "random_depth", "seed"],
            "lemmaB")
    kap = load_poly(L["kappa"], ["n", "k", "a", "b"], "lemmaB.kappa")
    pp = load_poly(L["p"], ["n", "n1", "g1", "D1", "V1"], "lemmaB.p")
    sd = jint(L["symbolic_depth"], "symbolic_depth")
    rt = jint(L["random_trials"], "random_trials")
    rd = jint(L["random_depth"], "random_depth")
    seed = jint(L["seed"], "seed")
    need(sd == PROTO["fixed_symbolic_depth"], "lemmaB: symbolic_depth protocol mismatch")
    need(rt == PROTO["fixed_random_trials"], "lemmaB: random_trials protocol mismatch")
    need(rd == PROTO["fixed_random_depth"], "lemmaB: random_depth protocol mismatch")
    need(seed == PROTO["lemmaB_seed"], "lemmaB: seed is not the protocol seed")
    # expected closed forms (independent construction)
    n, k, a, b = (Poly.var(4, i) for i in range(4))
    kexp = (n - 1 - k) * b - Fraction(1, 2) * (a * ((n - 2 - k) * (n - 1 - k)))
    need(kap.eq(kexp), "lemmaB: kappa formula mismatch")
    n_, n1, g1, D1, V1 = (Poly.var(5, i) for i in range(5))
    pexp = g1 + (n_ - n1) * D1 + Fraction(1, 2) * (V1 * ((n_ - n1) * (n_ - n1 - 1)))
    need(pp.eq(pexp), "lemmaB: p formula mismatch")
    key = (pkey(kap), pkey(pp), sd, rt, rd, seed)
    if key not in _LB_MEMO:
        _LB_MEMO[key] = lemmaB_identities(kap, pp, sd, rt, rd, seed)
    need(_LB_MEMO[key] == "ok", _LB_MEMO[key])
    record("V04", "Lemma B kernel identity g(n)=p(n)+sum kappa(n,k)g(k): symbolic to depth %d, %d random x %d"
           % (sd + 2, rt, rd))


def tail_identities(cD, cV, wb, wa, rt, dp, seed):
    try:
        rng = LCG(seed)
        for _ in range(rt):
            a_ = [rng.rat(-4, 4, 9) for _ in range(dp + 1)]
            b_ = [rng.rat(-4, 4, 7) for _ in range(dp + 1)]
            g, D, V = simulate(a_, b_, rng.rat(-5, 5, 3), rng.rat(-5, 5, 4), rng.rat(-5, 5, 5), dp)
            for nn in range(0, dp):
                for MM in (nn + 1, (nn + dp) >> 1, dp):
                    if MM <= nn:
                        continue
                    s = g[MM] + cD.ieval([nn, MM]) * D[MM] + cV.ieval([nn, MM]) * V[MM]
                    for ii in range(nn, MM):
                        s += wb.ieval([ii, nn]) * b_[ii] * g[ii] + wa.ieval([ii, nn]) * a_[ii] * g[ii]
                    need(s == g[nn], "tail: identity fails")
    except Reject as ex:
        return str(ex)
    return "ok"


def check_tail(c):
    T = obj(c["tail"], ["cD", "cV", "wb", "wa", "random_trials", "depth", "seed"], "tail")
    cD = load_poly(T["cD"], ["n", "M"], "tail.cD")
    cV = load_poly(T["cV"], ["n", "M"], "tail.cV")
    wb = load_poly(T["wb"], ["i", "n"], "tail.wb")
    wa = load_poly(T["wa"], ["k", "n"], "tail.wa")
    rt, dp, seed = jint(T["random_trials"], "t"), jint(T["depth"], "d"), jint(T["seed"], "s")
    need(rt == PROTO["fixed_tail_trials"] and dp == PROTO["fixed_tail_depth"], "tail: protocol mismatch")
    need(seed == PROTO["tail_seed"], "tail: seed is not the protocol seed")
    n, M = Poly.var(2, 0), Poly.var(2, 1)
    need(cD.eq(n - M), "tail: cD mismatch")
    need(cV.eq(Fraction(1, 2) * ((M - n) * (M - n + 1))), "tail: cV mismatch")
    i_, n_ = Poly.var(2, 0), Poly.var(2, 1)
    need(wb.eq(i_ - n_ + 1), "tail: wb mismatch")
    need(wa.eq(Fraction(1, 2) * ((i_ - n_ + 1) * (i_ - n_ + 2))), "tail: wa mismatch")
    key = (pkey(cD), pkey(cV), pkey(wb), pkey(wa), rt, dp, seed)
    if key not in _TAIL_MEMO:
        _TAIL_MEMO[key] = tail_identities(cD, cV, wb, wa, rt, dp, seed)
    need(_TAIL_MEMO[key] == "ok", _TAIL_MEMO[key])
    record("V05", "finite tail identity behind (*) verified on %d random exact systems, depth %d" % (rt, dp))


def check_sums(c):
    S = obj(c["sums"], ["w", "F", "doubling_gap", "check_upto", "renewal_series_depth"], "sums")
    w = load_poly(S["w"], ["m"], "sums.w")
    F = load_poly(S["F"], ["n"], "sums.F")
    gap = load_poly(S["doubling_gap"], ["n"], "sums.doubling_gap")
    up = jint(S["check_upto"], "check_upto")
    L = jint(S["renewal_series_depth"], "renewal_series_depth")
    need(up == PROTO["fixed_check_upto"] and L == PROTO["fixed_renewal_depth"], "sums: protocol mismatch")
    m = Poly.var(1, 0)
    need(w.eq(Fraction(1, 2) * ((m + 1) * (m + 2))), "sums: w mismatch")
    # F(n) - F(n-1) = w(n) as a polynomial identity, F(0) = 1
    Fm1 = Poly(1)
    for kk, v in F.t.items():
        Fm1 = Fm1 + v * _pow(m - 1, kk[0])
    need((F - Fm1).eq(w), "sums: F(n)-F(n-1) != w(n)")
    need(F.evaluate([0]) == 1, "sums: F(0) != 1")
    tot = Fraction(0)
    for nn in range(up + 1):
        tot += w.evaluate([nn])
        need(tot == F.evaluate([nn]), "sums: partial sum mismatch")
        need(F.evaluate([nn]) * 6 == (nn + 1) * (nn + 2) * (nn + 3), "sums: F closed form")
    need(gap.eq((m + 1) * (m + 2) * (m + 3) - m * m * m), "sums: gap mismatch")
    need(all(v > 0 for v in gap.t.values()), "sums: gap has a non-positive coefficient")
    # renewal series: (1-y)^3 * sum_{m<=L} w(m) y^m = 1 + O(y^{L+1})
    ser = [w.evaluate([j]) for j in range(L + 1)]
    cube = [Fraction(1), Fraction(-3), Fraction(3), Fraction(-1)]
    prod = u_mul(cube, ser)
    need(prod[0] == 1 and all(prod[j] == 0 for j in range(1, L + 1)), "sums: renewal series")
    record("V06", "sum_{m<=n} w(m) = (n+1)(n+2)(n+3)/6 (poly identity + n<=%d); gap 6n^2+11n+6; "
           "sum w(m)y^m=(1-y)^-3 to order %d" % (up, L))


def _pow(p, e):
    r = Poly.const(p.nv, 1)
    for _ in range(e):
        r = r * p
    return r


def check_rate(c):
    R = obj(c["rate"], ["gap_poly"], "rate")
    gp = load_poly(R["gap_poly"], ["u"], "rate.gap_poly")
    u = Poly.var(1, 0)
    need(gp.eq((1 - u * u * u) - _pow(1 - u, 3)), "rate: gap_poly != (1-u^3)-(1-u)^3")
    need(gp.eq(3 * u * (1 - u)), "rate: gap_poly != 3u(1-u)")
    record("V07", "(1-u^3)-(1-u)^3 = 3u(1-u) > 0 on (0,1): (3mu)^3 < 27 q0 (renewal vs Casoratian)")


def check_II2(c):
    T = obj(c["II2"], ["remainder_num", "remainder_den"], "II2")
    Rn = load_poly(T["remainder_num"], ["x", "p1", "e"], "II2.num")
    Rd = load_poly(T["remainder_den"], ["x", "p1", "e"], "II2.den")
    x, p1, e = (Poly.var(3, i) for i in range(3))
    xm1 = x - 1
    need(Rd.eq(x * xm1 * xm1), "II2: denominator != x(x-1)^2")
    # LHS * x (x-1)^2 where LHS = 1 - 27(1/27 - p1/(3x)) - (9(-1/3 + p1/(x-1) + e/(x-1)^2) + 3)
    #   = 9 p1/x - 9 p1/(x-1) - 9 e/(x-1)^2
    lhs = 9 * p1 * (xm1 * xm1) - 9 * p1 * (x * xm1) - 9 * e * x
    need(Rn.eq(lhs), "II2: remainder numerator mismatch")
    need(Rn.deg(0) <= Rd.deg(0) - 2, "II2: remainder is not O(x^-2)")
    record("V08", "(II-2) reduction: a_n = -27(Q-R_P)(n) + O(n^-2), b_n = 9p1/n + O(n^-2)")


def check_II3(c):
    T = obj(c["II3"], ["remainder_x4", "c_prime"], "II3")
    R = load_poly(T["remainder_x4"], ["x", "p2", "p3", "F", "r"], "II3.rem")
    Cp = load_poly(T["c_prime"], ["x", "p2", "p3", "F", "r"], "II3.cprime")
    x, p2, p3, F, r = (Poly.var(5, i) for i in range(5))
    cc = Fraction(1, 3) * (p2 + p3) + Fraction(2, 27) * r
    # x^4 (27 R_P - 1 + 9(P + 1/3)), R_P = 1/27 - p2/(3x^2) - c/x^3, P + 1/3 = p2/x^2 + p3/x^3 + F/x^4
    val = (-9 * p2 * x * x - 27 * cc * x) + (9 * p2 * x * x + 9 * p3 * x + 9 * F)
    need(R.eq(val), "II3: remainder mismatch")
    need(R.deg(0) <= 1, "II3: remainder degree in x")
    lin = Poly(5, {kk: v for kk, v in R.t.items() if kk[0] == 1})
    need((lin + Cp * x).iszero(), "II3: c_prime != -[x^1] remainder")
    need(Cp.eq(9 * p2 + 2 * r), "II3: c_prime != 9p2 + 2r")
    record("V09", "(II-3) reduction: Q >=_4 R_P  <=>  A >=_4 -c'/x^3, c' = 9p2 + (2/(3sqrt3))(1+9p2)^(3/2)")


EX_KEYS = {
    "E1": ["name", "role", "P", "Q", "p1", "b_closed", "a_closed", "n_start", "Lambda", "K",
           "cert_Lambda_a_minus_b", "cert_a_minus_K_over_n2", "hagihara_II2_holds",
           "x_times_Q_minus_RP_limit"],
    "E2": ["name", "role", "P", "Q", "p1", "b_closed", "a_closed", "n_start", "hagihara_II2_holds",
           "x_times_Q_minus_RP_limit"],
    "E3": ["name", "role", "P", "Q", "p1", "b_closed", "a_closed", "A_closed", "n_start",
           "hagihara_II2_holds", "x_times_Q_minus_RP_limit", "x2_times_Q_minus_RP_limit"],
}
ROLES = {"E1": "theorem_applies", "E2": "control_hagihara_success",
         "E3": "trap_A_negative_but_a_negative"}


def positive_for_all(r, n0, strict):
    """rational function r > 0 (strict) or >= 0 for every integer n >= n0.
    Certificate: after reduction to lowest terms with monic denominator, both numerator and
    denominator have nonnegative coefficients in m = n - n0, the denominator has positive constant
    term, and (if strict) so does the numerator."""
    num, den = rf_reduce(r)
    num, den = u_shift(num, n0), u_shift(den, n0)
    need(den and all(v >= 0 for v in den) and den[0] > 0,
         "positivity: denominator not certified positive")
    if not num:
        need(not strict, "positivity: zero function")
        return True
    need(all(v >= 0 for v in num), "positivity: numerator has a negative coefficient")
    if strict:
        need(num[0] > 0, "positivity: numerator vanishes at n0")
    return True


def check_examples(c):
    exs = jlist(c["examples"], "examples")
    need([e.get("name") if type(e) is dict else None for e in exs]
         == ["E1", "E2", "E3"], "examples: names/order")
    one3 = rf_const(Fraction(1, 3))
    for e in exs:
        nm = jstr(e["name"], "name")
        obj(e, EX_KEYS[nm], "example " + nm)
        need(jstr(e["role"], "role") == ROLES[nm], "%s: role" % nm)
        P = load_ratfun(e["P"], nm + ".P")
        Q = load_ratfun(e["Q"], nm + ".Q")
        # Bind the examples before any integer-root enumeration.
        expected_q = {"E1": ([-53, 2], [27, 54]), "E2": ([-53, 18], [27, 486]),
                      "E3": ([-9, -7, 1], [27, 54, 27])}
        need(P == ([2, -1], [3, 3]) and Q == expected_q[nm], nm + ": P or Q changed")
        n0 = jint(e["n_start"], nm + ".n_start")
        need(n0 == 1, "%s: n_start must be 1" % nm)
        # no poles of P,Q and no zeros of Q on N (all n >= 0)
        for poly, what in ((P[1], "pole of P"), (Q[1], "pole of Q"), (Q[0], "zero of Q")):
            need(all(rr < 0 for rr in u_integer_roots(poly)), "%s: %s on N" % (nm, what))
        p1 = rat(e["p1"], nm + ".p1")
        need(rf_limit_times_xk(rf_add(P, one3), 0) == 0, "%s: lim P != -1/3" % nm)
        need(rf_limit_times_xk(rf_add(P, one3), 1) == p1, "%s: p1 mismatch" % nm)
        need(p1 > 0, "%s: p1 must be > 0 (case II-2)" % nm)
        Bf = rf_add(rf_sc(P, 9), rf_const(3))                  # B(x)
        bf = rf_shift(Bf, -1)                                   # b_n = B(n-1)
        af = rf_add(rf_add(rf_const(1), rf_sc(Q, -27)), rf_sc(bf, -1))
        bcl = load_ratfun(e["b_closed"], nm + ".b_closed")
        acl = load_ratfun(e["a_closed"], nm + ".a_closed")
        need(rf_eq(bf, bcl), "%s: b_n closed form wrong" % nm)
        need(rf_eq(af, acl), "%s: a_n closed form wrong" % nm)
        RP = (u_trim([Fraction(-9) * p1, Fraction(1)]), [Fraction(0), Fraction(27)])  # (x-9p1)/(27x) = 1/27 - p1/(3x)
        D = rf_add(Q, rf_sc(RP, -1))
        lim1 = rat(e["x_times_Q_minus_RP_limit"], nm + ".lim1")
        need(rf_limit_times_xk(D, 1) == lim1, "%s: lim x(Q-R_P) mismatch" % nm)
        holds = lim1 > 0 or (lim1 == 0 and _deg_drop_ok(D, 2))
        need(jbool(e["hagihara_II2_holds"], nm) == holds, "%s: hagihara flag wrong" % nm)
        if nm == "E1":
            need(holds is False, "E1 must violate Hagihara (II-2)")
            Lam, K = rat(e["Lambda"], "Lambda"), rat(e["K"], "K")
            need(Lam == K == 1, "E1: expected Lambda = K = 1")
            # B(n) >= 0 for all n >= 0 and B -> 0 ; b_n >= 0 for n >= 1
            positive_for_all(Bf, 0, False)
            need(rf_limit_times_xk(Bf, 0) == 0, "E1: B does not tend to 0")
            positive_for_all(bf, n0, False)
            positive_for_all(af, n0, True)                     # a_n > 0
            lam_ab = rf_add(rf_sc(af, Lam), rf_sc(bf, -1))      # Lambda a_n - b_n >= 0
            positive_for_all(lam_ab, n0, False)
            akn = rf_add(af, (u_trim([-K]), [Fraction(0), Fraction(0), Fraction(1)]))
            positive_for_all(akn, n0, False)                   # a_n - K/n^2 >= 0
            # the stored cleared numerators (in m = n - n_start) must be the primitive
            # integer ones and have nonnegative coefficients
            for key, rfun in (("cert_Lambda_a_minus_b", lam_ab), ("cert_a_minus_K_over_n2", akn)):
                cl = [rat(v, key) for v in jlist(e[key], key)]
                need(cl == u_trim(cl), "E1: padded certificate")
                need(cl and all(v >= 0 for v in cl), "E1: %s has a negative coefficient" % key)
                tn = u_shift(rf_reduce(rfun)[0], n0)
                need(_proportional_pos(cl, tn), "E1: %s is not the cleared numerator" % key)
        elif nm == "E2":
            need(holds is True, "E2 must satisfy Hagihara (II-2)")
            positive_for_all(rf_sc(af, -1), n0, True)          # a_n < 0
        else:
            Acl = load_ratfun(e["A_closed"], "E3.A_closed")
            Af = rf_add(rf_add(rf_sc(P, 9), rf_sc(Q, 27)), rf_const(2))
            need(rf_eq(Af, Acl), "E3: A closed form wrong")
            positive_for_all(rf_sc(Af, -1), 0, True)           # A < 0 on N
            positive_for_all(rf_sc(af, -1), n0, True)          # a_n < 0
            need(holds is True, "E3 must satisfy Hagihara (II-2)")
            lim2 = rat(e["x2_times_Q_minus_RP_limit"], "E3.lim2")
            need(lim1 == 0 and rf_limit_times_xk(D, 2) == lim2, "E3: x^2 limit mismatch")
    record("V10", "examples E1 (Theorem 1 hypotheses, Hagihara II-2 fails), E2 (control), E3 (trap) exact")


def _deg_drop_ok(r, k):
    try:
        rf_limit_times_xk(r, k)
        return True
    except Reject:
        return False


def _primitive(a):
    """canonical primitive integer polynomial (content 1, positive leading coefficient)"""
    a = u_trim(a)
    need(a, "primitive of zero polynomial")
    L = 1
    for c in a:
        L = L * c.denominator // _gcd(L, c.denominator)
    z = [int(c * L) for c in a]
    g = 0
    for v in z:
        g = _gcd(g, v)
    if z[-1] < 0:
        g = -g
    return [Fraction(v // g) for v in z]


def _proportional_pos(a, b):
    """a must be exactly the canonical primitive form of b"""
    a, b = u_trim(a), u_trim(b)
    return bool(a) and bool(b) and a == _primitive(b)


_ORBIT_MEMO = {}


def orbit(P, Q, init, nmax):
    key = (tuple(P[0]), tuple(P[1]), tuple(Q[0]), tuple(Q[1]), tuple(init), nmax)
    if key not in _ORBIT_MEMO:
        f = [Fraction(v) for v in init]
        for n in range(nmax - 3):
            f.append(f[n + 2] + rf_eval(P, n) * f[n + 1] + rf_eval(Q, n) * f[n])
        _ORBIT_MEMO[key] = f
    return _ORBIT_MEMO[key]


def sgn(v):
    return (v > 0) - (v < 0)


_FACTS_MEMO = {}


def orbit_facts(P, Q, bcl, init, nmax):
    key = (tuple(P[0]), tuple(P[1]), tuple(Q[0]), tuple(Q[1]), tuple(bcl[0]), tuple(bcl[1]),
           tuple(init), nmax)
    if key in _FACTS_MEMO:
        return _FACTS_MEMO[key]
    f = orbit(P, Q, init, nmax)
    need(len(f) == nmax, "orbit length")
    sc = [n for n in range(1, nmax) if sgn(f[n]) != sgn(f[n - 1])]
    nneg = sum(1 for v in f if v < 0)
    g = [Fraction(3) ** n * v for n, v in enumerate(f)]
    n1 = None
    for n in range(1, nmax - 2):
        if g[n] <= 0:
            break
        Vn = g[n + 2] - 2 * g[n + 1] + g[n] - rf_eval(bcl, n) * g[n]
        if Vn < 0:
            n1 = n
            break
    fn = None
    if n1 is not None:
        for n in range(n1, nmax):
            if g[n] < 0:
                fn = n
                break
    _FACTS_MEMO[key] = (sc, nneg, n1, fn)
    return _FACTS_MEMO[key]


_CAS_MEMO = {}


def casoratian_ok(P, Q, nmax):
    """g-scale Casoratian W(n) = det[g_i(n+j)] of the unit-vector solutions:
    W(0) = 27 and W(n+1) = 27 Q(n) W(n) exactly for 0 <= n <= nmax-4."""
    key = (tuple(P[0]), tuple(P[1]), tuple(Q[0]), tuple(Q[1]), nmax)
    if key in _CAS_MEMO:
        return _CAS_MEMO[key]
    G = [[Fraction(3) ** n * v for n, v in enumerate(orbit(P, Q, u, nmax))]
         for u in ([1, 0, 0], [0, 1, 0], [0, 0, 1])]

    def W(n):
        m = [[G[i][n + j] for j in range(3)] for i in range(3)]
        return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
                - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
                + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))
    ok = True
    prev = W(0)
    if prev != 27:
        ok = False
    for n in range(0, nmax - 3):
        cur = W(n + 1)
        if cur != 27 * rf_eval(Q, n) * prev:
            ok = False
        prev = cur
    _CAS_MEMO[key] = ok
    return ok


def check_orbit(c):
    O = obj(c["orbit"], ["example", "nmax", "runs"], "orbit")
    need(jstr(O["example"], "orbit.example") == "E1", "orbit: must use E1")
    nmax = jint(O["nmax"], "nmax")
    need(nmax == PROTO["fixed_nmax"], "orbit: nmax protocol mismatch")
    e1 = jlist(c["examples"], "examples")[0]
    P = load_ratfun(e1["P"], "E1.P")
    Q = load_ratfun(e1["Q"], "E1.Q")
    bcl = load_ratfun(e1["b_closed"], "E1.b")
    runs = jlist(O["runs"], "runs")
    expected = [[1, 1, 1], [1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 2, 3], [3, -1, 2]]
    need(len(runs) == len(expected), "orbit: run count")
    inits = []
    total_sc = 0
    for r in runs:
        r = obj(r, ["init", "sign_change_indices", "num_negative",
                    "first_V_negative_while_positive", "first_negative_after"], "run")
        init = [jint(v, "init") for v in jlist(r["init"], "init")]
        need(len(init) == 3 and any(init), "run: init")
        need(init not in inits, "run: duplicate init")
        need(init == expected[len(inits)], "orbit: wrong initial triple")
        inits.append(init)
        sc, nneg, n1, fn = orbit_facts(P, Q, bcl, init, nmax)
        claimed = [jint(v, "sc") for v in jlist(r["sign_change_indices"], "sc")]
        need(claimed == sc, "orbit %s: sign change list mismatch" % init)
        need(jint(r["num_negative"], "nn") == nneg, "orbit: num_negative")
        cl1 = r["first_V_negative_while_positive"]
        need(cl1 is None if n1 is None else (type(cl1) is int and cl1 == n1), "orbit: V index")
        cl2 = r["first_negative_after"]
        need(cl2 is None if fn is None else (type(cl2) is int and cl2 == fn), "orbit: first neg")
        need(len(sc) >= 10, "orbit: expected oscillation not observed")
        total_sc += len(sc)
    for u in ([1, 0, 0], [0, 1, 0], [0, 0, 1]):
        need(u in inits, "orbit: unit vector runs missing")
    need(casoratian_ok(P, Q, nmax), "orbit: Casoratian recursion fails")
    record("V11", "E1 exact orbits to n=%d: %d sign changes over %d runs; Casoratian W(n+1)=27Q(n)W(n)"
           % (nmax - 1, total_sc, len(runs)))


TOP = ["schema", "target", "operator", "lemmaB", "tail", "sums", "rate", "II2", "II3",
       "examples", "orbit"]


def verify_text(text):
    del RESULTS[:]
    c = strict_json(text)
    obj(c, TOP, "top")
    need(jstr(c["schema"], "schema") == "candidate-wave2-cert-v1", "schema id")
    need(jstr(c["target"], "target") ==
         "Hagihara arXiv:2611.10920v2 Conjecture 3.3, case (II-2): p0=-1/3, p1>0", "target")
    record("V01", "strict JSON parse and schema")
    check_operator(c)
    check_lemmaB(c)
    check_tail(c)
    check_sums(c)
    check_rate(c)
    check_II2(c)
    check_II3(c)
    check_examples(c)
    check_orbit(c)
    return list(RESULTS)


def main(argv):
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.abspath(__file__), "r", encoding="utf-8") as fh:
        src = fh.read()
    try:
        self_audit(src)
    except Reject as ex:
        print("REJECT", ex)
        return 2
    path = argv[1] if len(argv) > 1 else os.path.join(here, "cert", "wave2_certificate.json")
    if len(argv) > 2:
        print("REJECT usage: verify_wave2_exact.py [certificate.json]")
        return 1
    try:
        with open(path, "rb") as fh:
            raw = fh.read(65537)
        need(len(raw) <= 65536, "oversize certificate")
        text = raw.decode("utf-8", "strict")
        print("V00 PASS self-audit (no float/'/'/assert/eval; imports %s)" % sorted(ALLOWED_IMPORTS))
        res = verify_text(text)
    except (Reject, UnicodeDecodeError, OSError) as ex:
        print("REJECT", ex)
        return 1
    except Exception as ex:  # fail closed on any unexpected structure
        print("REJECT unexpected %s" % type(ex).__name__)
        return 1
    for line in res:
        print(line)
    print("ACCEPT (%d checks)" % (len(res) + 1))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
