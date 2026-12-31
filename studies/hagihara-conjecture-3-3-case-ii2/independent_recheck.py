#!/usr/bin/env python3
"""Independent exact re-check of claims R1-R10 of CLAIMS_SPEC.md.

Written from the spec alone.  Exact arithmetic only (int, fractions.Fraction).
Own strict JSON parser, own multivariate polynomial arithmetic, own PRNG.

Usage: python3 -I -B independent_recheck.py [path/to/wave2_certificate.json]
"""

import ast
import os
import re
import sys
from fractions import Fraction
from math import gcd, isqrt, lcm


class CheckError(Exception):
    """A recomputation or validation failure."""


class SchemaError(Exception):
    """The certificate is malformed or violates the strict format."""


# ---------------------------------------------------------------------------
# Self audit of this source file
# ---------------------------------------------------------------------------

FORBIDDEN_NAMES = ('float', 'eval', 'exec')


def self_audit():
    path = os.path.abspath(__file__)
    with open(path, 'r', encoding='utf-8') as fh:
        src = fh.read()
    tree = ast.parse(src, filename=path)
    problems = []
    for node in ast.walk(tree):
        line = getattr(node, 'lineno', 0)
        if isinstance(node, ast.Constant):
            if type(node.value).__name__ in ('float', 'complex'):
                problems.append('float/complex constant at line %d' % line)
        elif isinstance(node, ast.BinOp):
            if isinstance(node.op, (ast.Div, ast.FloorDiv)):
                problems.append('division operator at line %d' % line)
        elif isinstance(node, ast.AugAssign):
            if isinstance(node.op, (ast.Div, ast.FloorDiv)):
                problems.append('augmented division at line %d' % line)
        elif isinstance(node, ast.Assert):
            problems.append('assert statement at line %d' % line)
        elif isinstance(node, ast.Call):
            f = node.func
            name = None
            if isinstance(f, ast.Name):
                name = f.id
            elif isinstance(f, ast.Attribute):
                name = f.attr
            if name in FORBIDDEN_NAMES:
                problems.append('call to %s at line %d' % (name, line))
        elif isinstance(node, ast.Name):
            if node.id in FORBIDDEN_NAMES:
                problems.append('reference to %s at line %d' % (node.id, line))
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            mods = [a.name for a in node.names]
            if isinstance(node, ast.ImportFrom):
                mods = [node.module or '']
            for m in mods:
                if m.split('.')[0] not in ('ast', 'os', 're', 'sys', 'fractions', 'math'):
                    problems.append('non-whitelisted import %s at line %d' % (m, line))
    return problems


# ---------------------------------------------------------------------------
# Strict JSON parser
# ---------------------------------------------------------------------------

_DIGITS = '0123456789'
_HEX = '0123456789abcdefABCDEF'
_WS = ' \t\n\r'
_ESC = {'"': '"', '\\': '\\', '/': '/', 'b': '\b', 'f': '\f', 'n': '\n', 'r': '\r', 't': '\t'}
_MAX_DEPTH = 64


class StrictJSONParser:
    def __init__(self, text):
        self.s = text
        self.i = 0
        self.n = len(text)
        self.depth = 0

    def fail(self, msg):
        raise SchemaError('JSON: %s at offset %d' % (msg, self.i))

    def ws(self):
        while self.i < self.n and self.s[self.i] in _WS:
            self.i += 1

    def parse(self):
        self.ws()
        v = self.value()
        self.ws()
        if self.i != self.n:
            self.fail('trailing garbage')
        return v

    def value(self):
        if self.i >= self.n:
            self.fail('unexpected end of input')
        c = self.s[self.i]
        if c == '{':
            return self.obj()
        if c == '[':
            return self.arr()
        if c == '"':
            return self.string()
        if c == '-' or c in _DIGITS:
            return self.number()
        for lit, val in (('true', True), ('false', False), ('null', None)):
            if self.s.startswith(lit, self.i):
                self.i += len(lit)
                return val
        self.fail('unexpected character %r' % c)
        return None

    def enter(self):
        self.depth += 1
        if self.depth > _MAX_DEPTH:
            self.fail('nesting too deep')

    def obj(self):
        self.enter()
        self.i += 1
        out = {}
        self.ws()
        if self.i < self.n and self.s[self.i] == '}':
            self.i += 1
            self.depth -= 1
            return out
        while True:
            self.ws()
            if self.i >= self.n or self.s[self.i] != '"':
                self.fail('expected string key')
            k = self.string()
            if k in out:
                self.fail('duplicate key %r' % k)
            self.ws()
            if self.i >= self.n or self.s[self.i] != ':':
                self.fail('expected colon')
            self.i += 1
            self.ws()
            out[k] = self.value()
            self.ws()
            if self.i >= self.n:
                self.fail('unterminated object')
            c = self.s[self.i]
            self.i += 1
            if c == '}':
                self.depth -= 1
                return out
            if c != ',':
                self.fail('expected comma or }')

    def arr(self):
        self.enter()
        self.i += 1
        out = []
        self.ws()
        if self.i < self.n and self.s[self.i] == ']':
            self.i += 1
            self.depth -= 1
            return out
        while True:
            self.ws()
            out.append(self.value())
            self.ws()
            if self.i >= self.n:
                self.fail('unterminated array')
            c = self.s[self.i]
            self.i += 1
            if c == ']':
                self.depth -= 1
                return out
            if c != ',':
                self.fail('expected comma or ]')

    def hex4(self):
        h = self.s[self.i:self.i + 4]
        if len(h) != 4 or any(ch not in _HEX for ch in h):
            self.fail('bad \\u escape')
        self.i += 4
        return int(h, 16)

    def string(self):
        self.i += 1
        buf = []
        while True:
            if self.i >= self.n:
                self.fail('unterminated string')
            c = self.s[self.i]
            if c == '"':
                self.i += 1
                return ''.join(buf)
            if ord(c) < 0x20:
                self.fail('control character in string')
            if 0xD800 <= ord(c) <= 0xDFFF:
                self.fail('raw surrogate in string')
            if c != '\\':
                buf.append(c)
                self.i += 1
                continue
            self.i += 1
            if self.i >= self.n:
                self.fail('unterminated escape')
            e = self.s[self.i]
            self.i += 1
            if e in _ESC:
                buf.append(_ESC[e])
            elif e == 'u':
                cp = self.hex4()
                if 0xDC00 <= cp <= 0xDFFF:
                    self.fail('unpaired low surrogate')
                if 0xD800 <= cp <= 0xDBFF:
                    if not self.s.startswith('\\u', self.i):
                        self.fail('unpaired high surrogate')
                    self.i += 2
                    lo = self.hex4()
                    if not 0xDC00 <= lo <= 0xDFFF:
                        self.fail('unpaired high surrogate')
                    cp = 0x10000 + ((cp - 0xD800) << 10) + (lo - 0xDC00)
                buf.append(chr(cp))
            else:
                self.fail('invalid escape')

    def number(self):
        start = self.i
        if self.s[self.i] == '-':
            self.i += 1
        if self.i >= self.n or self.s[self.i] not in _DIGITS:
            self.fail('bad number')
        if self.s[self.i] == '0':
            self.i += 1
            if self.i < self.n and self.s[self.i] in _DIGITS:
                self.fail('leading zero in number')
        else:
            while self.i < self.n and self.s[self.i] in _DIGITS:
                self.i += 1
        if self.i < self.n and self.s[self.i] in '.eE':
            self.fail('non-integer number (float/exponent) rejected')
        tok = self.s[start:self.i]
        if tok == '-0':
            self.fail('-0 rejected')
        if len(tok) > 4000:
            self.fail('number too long')
        return int(tok)


def load_json_strict(path):
    with open(path, 'rb') as fh:
        raw = fh.read(65537)
    if len(raw) > 65536:
        raise SchemaError('oversize certificate')
    if raw.startswith(b'\xef\xbb\xbf'):
        raise SchemaError('JSON: byte order mark rejected')
    try:
        text = raw.decode('utf-8', 'strict')
    except UnicodeDecodeError as exc:
        raise SchemaError('JSON: invalid UTF-8 (%s)' % exc.reason)
    return StrictJSONParser(text).parse()


# ---------------------------------------------------------------------------
# Typed accessors
# ---------------------------------------------------------------------------

RAT_RE = re.compile(r'-?(0|[1-9][0-9]*)(/[1-9][0-9]*)?')


def req_dict(x, ctx, keys):
    if type(x) is not dict:
        raise SchemaError('%s: expected object' % ctx)
    got = set(x.keys())
    want = set(keys)
    if got != want:
        raise SchemaError('%s: keys %s != expected %s' % (ctx, sorted(got), sorted(want)))
    return x


def req_list(x, ctx, length=None):
    if type(x) is not list:
        raise SchemaError('%s: expected array' % ctx)
    if length is not None and len(x) != length:
        raise SchemaError('%s: expected length %d' % (ctx, length))
    return x


def req_int(x, ctx, lo=None, hi=None):
    if type(x) is not int:
        raise SchemaError('%s: expected int (booleans rejected)' % ctx)
    if lo is not None and x < lo:
        raise SchemaError('%s: %d < %d' % (ctx, x, lo))
    if hi is not None and x > hi:
        raise SchemaError('%s: %d > %d' % (ctx, x, hi))
    return x


def req_int_or_null(x, ctx):
    if x is None:
        return None
    return req_int(x, ctx)


def req_bool(x, ctx):
    if type(x) is not bool:
        raise SchemaError('%s: expected boolean' % ctx)
    return x


def req_str(x, ctx):
    if type(x) is not str or not x:
        raise SchemaError('%s: expected non-empty string' % ctx)
    return x


def parse_rat(x, ctx):
    if type(x) is not str:
        raise SchemaError('%s: rational must be a string' % ctx)
    if len(x) > 128 or re.fullmatch(RAT_RE, x) is None:
        raise SchemaError('%s: bad rational %r' % (ctx, x))
    if x == '-0' or x.startswith('-0/'):
        raise SchemaError('%s: -0 rejected' % ctx)
    if '/' in x:
        ps, qs = x.split('/')
        p = int(ps)
        q = int(qs)
        if q <= 1:
            raise SchemaError('%s: denominator must be > 1' % ctx)
        if gcd(abs(p), q) != 1:
            raise SchemaError('%s: %r not in lowest terms' % (ctx, x))
        return Fraction(p, q)
    return Fraction(int(x))


# ---------------------------------------------------------------------------
# Exact helpers
# ---------------------------------------------------------------------------

def fr(x):
    t = type(x)
    if t is Fraction:
        return x
    if t is int:
        return Fraction(x)
    raise CheckError('non-exact scalar of type %s' % t.__name__)


def inv(x):
    x = fr(x)
    if x == 0:
        raise CheckError('inverse of zero')
    return Fraction(x.denominator, x.numerator)


def sign(x):
    if x > 0:
        return 1
    if x < 0:
        return -1
    return 0


def fstr(x):
    return str(fr(x))


# ---------------------------------------------------------------------------
# Multivariate polynomials over Q
#   monomial = tuple of (varname, exponent>0) sorted by varname
# ---------------------------------------------------------------------------

def mono_mul(a, b):
    if not a:
        return b
    if not b:
        return a
    d = dict(a)
    for v, e in b:
        d[v] = d.get(v, 0) + e
    return tuple(sorted(d.items()))


class Poly:
    __slots__ = ('t',)
    __hash__ = None

    def __init__(self, terms=None):
        self.t = {}
        if terms:
            for m, c in terms.items():
                c = fr(c)
                if c != 0:
                    self.t[tuple(sorted(m))] = self.t.get(tuple(sorted(m)), Fraction(0)) + c
            self.t = {m: c for m, c in self.t.items() if c != 0}

    @staticmethod
    def const(c):
        return Poly({(): fr(c)})

    @staticmethod
    def var(name, e=1):
        return Poly({((name, e),): 1})

    @staticmethod
    def lift(x):
        if isinstance(x, Poly):
            return x
        return Poly.const(x)

    @staticmethod
    def from_coeffs(coeffs, v):
        out = {}
        for k, c in enumerate(coeffs):
            c = fr(c)
            if c != 0:
                out[((v, k),) if k else ()] = c
        return Poly(out)

    def _raw(self, d):
        p = Poly()
        p.t = d
        return p

    def __add__(self, o):
        o = Poly.lift(o)
        r = dict(self.t)
        for m, c in o.t.items():
            v = r.get(m, 0) + c
            if v != 0:
                r[m] = v
            else:
                r.pop(m, None)
        return self._raw(r)

    __radd__ = __add__

    def __neg__(self):
        return self._raw({m: -c for m, c in self.t.items()})

    def __sub__(self, o):
        return self + (-Poly.lift(o))

    def __rsub__(self, o):
        return Poly.lift(o) - self

    def __mul__(self, o):
        o = Poly.lift(o)
        r = {}
        for m1, c1 in self.t.items():
            for m2, c2 in o.t.items():
                m = mono_mul(m1, m2)
                v = r.get(m, 0) + c1 * c2
                if v != 0:
                    r[m] = v
                else:
                    r.pop(m, None)
        return self._raw(r)

    __rmul__ = __mul__

    def __pow__(self, e):
        if type(e) is not int or e < 0:
            raise CheckError('bad exponent')
        r = Poly.const(1)
        for _ in range(e):
            r = r * self
        return r

    def __eq__(self, o):
        if not isinstance(o, Poly):
            o = Poly.lift(o)
        return self.t == o.t

    def __ne__(self, o):
        return not self.__eq__(o)

    def is_zero(self):
        return not self.t

    def variables(self):
        s = set()
        for m in self.t:
            for v, _ in m:
                s.add(v)
        return s

    def subst(self, mapping):
        out = Poly()
        cache = {}
        for m, c in self.t.items():
            term = Poly.const(c)
            for v, e in m:
                if v in mapping:
                    key = (v, e)
                    if key not in cache:
                        cache[key] = Poly.lift(mapping[v]) ** e
                    term = term * cache[key]
                else:
                    term = term * Poly.var(v, e)
            out = out + term
        return out

    def evaluate(self, values):
        tot = Fraction(0)
        for m, c in self.t.items():
            term = c
            for v, e in m:
                if v not in values:
                    raise CheckError('unbound variable %s' % v)
                term = term * fr(values[v]) ** e
            tot += term
        return tot

    def deg(self, v):
        d = -1
        for m in self.t:
            e = 0
            for w, k in m:
                if w == v:
                    e = k
            d = max(d, e)
        return d

    def coeff(self, v, k):
        """Coefficient of v^k (a Poly in the remaining variables)."""
        out = {}
        for m, c in self.t.items():
            e = 0
            rest = []
            for w, j in m:
                if w == v:
                    e = j
                else:
                    rest.append((w, j))
            if e == k:
                out[tuple(rest)] = c
        return Poly(out)

    def const_value(self):
        if self.variables():
            raise CheckError('not a constant polynomial')
        return self.t.get((), Fraction(0))

    def coeff_list(self, v):
        extra = self.variables() - {v}
        if extra:
            raise CheckError('not univariate in %s (has %s)' % (v, sorted(extra)))
        d = self.deg(v)
        return [self.coeff(v, k).const_value() for k in range(d + 1)]

    def __repr__(self):
        if not self.t:
            return '0'
        parts = []
        for m in sorted(self.t, key=lambda mm: (tuple((v, -e) for v, e in mm))):
            mon = '*'.join(v if e == 1 else '%s^%d' % (v, e) for v, e in m)
            c = self.t[m]
            parts.append('(%s)%s' % (c, ('*' + mon) if mon else ''))
        return ' + '.join(parts)


def X(name):
    return Poly.var(name)


def C(c):
    return Poly.const(c)


class RF:
    """Rational function num/den, num and den Polys; equality by cross-multiplication."""
    __slots__ = ('num', 'den')
    __hash__ = None

    def __init__(self, num, den=None):
        self.num = Poly.lift(num)
        self.den = Poly.const(1) if den is None else Poly.lift(den)
        if self.den.is_zero():
            raise CheckError('zero denominator')

    @staticmethod
    def lift(x):
        return x if isinstance(x, RF) else RF(x)

    def __add__(self, o):
        o = RF.lift(o)
        return RF(self.num * o.den + o.num * self.den, self.den * o.den)

    __radd__ = __add__

    def __neg__(self):
        return RF(-self.num, self.den)

    def __sub__(self, o):
        return self + (-RF.lift(o))

    def __rsub__(self, o):
        return RF.lift(o) - self

    def __mul__(self, o):
        o = RF.lift(o)
        return RF(self.num * o.num, self.den * o.den)

    __rmul__ = __mul__

    def reciprocal(self):
        if self.num.is_zero():
            raise CheckError('reciprocal of zero')
        return RF(self.den, self.num)

    def __eq__(self, o):
        o = RF.lift(o)
        return self.num * o.den == o.num * self.den

    def __ne__(self, o):
        return not self.__eq__(o)

    def subst(self, mapping):
        return RF(self.num.subst(mapping), self.den.subst(mapping))


# ---------------------------------------------------------------------------
# Univariate helpers on coefficient lists (ascending)
# ---------------------------------------------------------------------------

def trim(c):
    c = [fr(x) for x in c]
    while c and c[-1] == 0:
        c.pop()
    return c


def ucl_divmod(a, b):
    a = trim(a)
    b = trim(b)
    if not b:
        raise CheckError('polynomial division by zero')
    q = [Fraction(0)] * max(len(a) - len(b) + 1, 1)
    r = list(a)
    ib = inv(b[-1])
    while len(r) >= len(b) and r:
        k = len(r) - len(b)
        f = r[-1] * ib
        q[k] = f
        for j, bj in enumerate(b):
            r[k + j] -= f * bj
        r = trim(r)
    return trim(q), r


def ucl_gcd_monic(a, b):
    a = trim(a)
    b = trim(b)
    while b:
        _, r = ucl_divmod(a, b)
        a, b = b, r
    if not a:
        raise CheckError('gcd of zero polynomials')
    il = inv(a[-1])
    return [x * il for x in a]


def ucl_eval(c, x):
    tot = Fraction(0)
    for k in range(len(c) - 1, -1, -1):
        tot = tot * x + c[k]
    return tot


def to_integer_coeffs(c):
    c = trim(c)
    L = 1
    for x in c:
        L = lcm(L, x.denominator)
    return [int(x * L) for x in c]


def primitive_form(c):
    """Integer multiple of c with content 1, sign of the leading coefficient kept."""
    ic = to_integer_coeffs(c)
    if not ic:
        return []
    g = 0
    for v in ic:
        g = gcd(g, v)
    out = []
    for v in ic:
        q, rem = divmod(v, g)
        if rem != 0:
            raise CheckError('content does not divide')
        out.append(q)
    return out


def nonvanishing_on_N(c):
    """True iff the polynomial with coefficient list c has no root in {0,1,2,...}.

    Rational root theorem: an integer root r of an integer polynomial with
    constant term c0 != 0 divides c0; r = 0 is a root iff c0 == 0.
    Returns (ok, witness_root_or_None, tested_candidates)."""
    ic = to_integer_coeffs(c)
    if not ic:
        return False, 0, 0
    c0 = ic[0]
    if c0 == 0:
        return False, 0, 1
    a0 = abs(c0)
    divisors = set()
    for d in range(1, isqrt(a0) + 1):
        q, rem = divmod(a0, d)
        if rem == 0:
            divisors.add(d)
            divisors.add(q)
    for d in sorted(divisors):
        if ucl_eval([Fraction(v) for v in ic], Fraction(d)) == 0:
            return False, d, len(divisors)
    return True, None, len(divisors)


def deg_lc(c):
    c = trim(c)
    if not c:
        return None, Fraction(0)
    return len(c) - 1, c[-1]


def limit_times_xpow(rf, j, v='x'):
    """lim_{x->inf} x^j * rf(x) for univariate rf. Returns Fraction, or None if infinite."""
    n = rf.num.coeff_list(v)
    d = rf.den.coeff_list(v)
    dn, ln = deg_lc(n)
    dd, ld = deg_lc(d)
    if dn is None:
        return Fraction(0)
    e = dn + j - dd
    if e < 0:
        return Fraction(0)
    if e == 0:
        return ln * inv(ld)
    return None


def shift_to_m(rf, v='x', w='m', offset=1):
    """Substitute v = w + offset; return (num coeffs, den coeffs) in w."""
    sub = {v: X(w) + C(offset)}
    r = rf.subst(sub)
    return r.num.coeff_list(w), r.den.coeff_list(w)


def positivity_certificate(rf, strict, v='x', offset=1):
    """Prove rf(n) > 0 (strict) or >= 0 for every real n >= offset.

    With n = m + offset: write rf = N(m)/D(m).  If all coefficients of D are
    >= 0 with D(0) > 0, then D(m) > 0 for m >= 0; if all coefficients of N are
    >= 0 then N(m) >= 0, and N(0) > 0 additionally gives N(m) > 0."""
    N, D = shift_to_m(rf, v, 'm', offset)
    N = trim(N)
    D = trim(D)
    if D and D[-1] < 0:
        N = [-x for x in N]
        D = [-x for x in D]
    okD = bool(D) and all(x >= 0 for x in D) and D[0] > 0
    okN = all(x >= 0 for x in N)
    if strict:
        okN = okN and bool(N) and N[0] > 0
    return okD and okN, N, D


def reduce_univariate(rf, v):
    """Lowest-terms form of a univariate rational function, normalised so that
    the denominator is monic.  Returns (num coeffs, den coeffs)."""
    n = trim(rf.num.coeff_list(v))
    d = trim(rf.den.coeff_list(v))
    if not n:
        return [], [Fraction(1)]
    g = ucl_gcd_monic(n, d)
    nq, nr = ucl_divmod(n, g)
    dq, dr = ucl_divmod(d, g)
    if nr or dr:
        raise CheckError('gcd does not divide')
    il = inv(dq[-1])
    return [x * il for x in nq], [x * il for x in dq]


def clist(c):
    return '[' + ', '.join(fstr(x) for x in trim(c)) + ']'


# ---------------------------------------------------------------------------
# Deterministic PRNG (64-bit LCG, own implementation)
# ---------------------------------------------------------------------------

class LCG:
    def __init__(self, seed):
        self.s = (seed * 2862933555777941757 + 3037000493) % (1 << 64)

    def nxt(self):
        self.s = (self.s * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        return self.s >> 33

    def randint(self, lo, hi):
        return lo + self.nxt() % (hi - lo + 1)

    def rat(self):
        return Fraction(self.randint(-40, 40), self.randint(1, 17))


# ---------------------------------------------------------------------------
# Check bookkeeping
# ---------------------------------------------------------------------------

class Results:
    def __init__(self):
        self.rows = []

    def add(self, cid, ok, detail=''):
        ok = bool(ok)
        self.rows.append((cid, ok))
        print('%s %s%s' % ('PASS' if ok else 'FAIL', cid, (': ' + detail) if detail else ''))
        return ok

    def run(self, cid, fn):
        """fn() returns (ok, detail).  Exceptions become failures."""
        try:
            ok, detail = fn()
        except (CheckError, SchemaError, ValueError, ZeroDivisionError, KeyError,
                TypeError, IndexError, ArithmeticError, RecursionError) as exc:
            ok, detail = False, 'exception %s: %s' % (type(exc).__name__, exc)
        return self.add(cid, ok, detail)


def peq(a, b):
    return a == b


# ---------------------------------------------------------------------------
# Certificate schema
# ---------------------------------------------------------------------------

def parse_poly(obj, ctx, expected_vars):
    req_dict(obj, ctx, ('vars', 'terms'))
    vs = req_list(obj['vars'], ctx + '.vars')
    for k, v in enumerate(vs):
        req_str(v, '%s.vars[%d]' % (ctx, k))
    if vs != list(expected_vars):
        raise SchemaError('%s: vars %r != expected %r' % (ctx, vs, list(expected_vars)))
    terms = req_list(obj['terms'], ctx + '.terms')
    previous = None
    out = {}
    for j, t in enumerate(terms):
        tc = '%s.terms[%d]' % (ctx, j)
        req_list(t, tc, 2)
        ex = req_list(t[0], tc + '[0]', len(vs))
        exps = tuple(req_int(e, '%s[0][%d]' % (tc, q), 0, 64) for q, e in enumerate(ex))
        if previous is not None and exps >= previous:
            raise SchemaError('%s: expected descending distinct terms' % tc)
        previous = exps
        c = parse_rat(t[1], tc + '[1]')
        if c == 0:
            raise SchemaError('%s: zero coefficient stored' % tc)
        mono = tuple(sorted((vs[q], e) for q, e in enumerate(exps) if e > 0))
        out[mono] = c
    return Poly(out)


def parse_coeff_list(obj, ctx):
    lst = req_list(obj, ctx)
    if not 1 <= len(lst) <= 4 or lst[-1] == '0':
        raise SchemaError('%s: wrong length or padded coefficients' % ctx)
    return [parse_rat(x, '%s[%d]' % (ctx, k)) for k, x in enumerate(lst)]


def parse_rf(obj, ctx, v='x'):
    req_dict(obj, ctx, ('num', 'den'))
    num = parse_coeff_list(obj['num'], ctx + '.num')
    den = parse_coeff_list(obj['den'], ctx + '.den')
    for nm, lst in (('num', num), ('den', den)):
        if lst[-1] == 0:
            raise SchemaError('%s.%s: leading coefficient is zero' % (ctx, nm))
    if len(ucl_gcd_monic(num, den)) != 1:
        raise SchemaError('%s: common polynomial factor' % ctx)
    return RF(Poly.from_coeffs(num, v), Poly.from_coeffs(den, v))


TOP_KEYS = ('II2', 'II3', 'examples', 'lemmaB', 'operator', 'orbit', 'rate',
            'schema', 'sums', 'tail', 'target')

EX_KEYS = {
    'E1': ('K', 'Lambda', 'P', 'Q', 'a_closed', 'b_closed', 'cert_Lambda_a_minus_b',
           'cert_a_minus_K_over_n2', 'hagihara_II2_holds', 'n_start', 'name', 'p1', 'role',
           'x_times_Q_minus_RP_limit'),
    'E2': ('P', 'Q', 'a_closed', 'b_closed', 'hagihara_II2_holds', 'n_start', 'name', 'p1',
           'role', 'x_times_Q_minus_RP_limit'),
    'E3': ('A_closed', 'P', 'Q', 'a_closed', 'b_closed', 'hagihara_II2_holds', 'n_start',
           'name', 'p1', 'role', 'x2_times_Q_minus_RP_limit', 'x_times_Q_minus_RP_limit'),
}

RUN_KEYS = ('first_V_negative_while_positive', 'first_negative_after', 'init',
            'num_negative', 'sign_change_indices')

PARAM_MAX = 1000


def parse_certificate(raw):
    c = {}
    req_dict(raw, 'root', TOP_KEYS)
    if req_str(raw['schema'], 'schema') != 'candidate-wave2-cert-v1':
        raise SchemaError('schema: unexpected value %r' % raw['schema'])
    c['target'] = req_str(raw['target'], 'target')
    if c['target'] != 'Hagihara arXiv:2611.10920v2 Conjecture 3.3, case (II-2): p0=-1/3, p1>0':
        raise SchemaError('unexpected statement')

    op = req_dict(raw['operator'], 'operator', ('A', 'B', 'a_plus_b', 'g_scale'))
    c['op_A'] = parse_poly(op['A'], 'operator.A', ('P', 'Q'))
    c['op_B'] = parse_poly(op['B'], 'operator.B', ('P', 'Q'))
    c['op_apb'] = parse_poly(op['a_plus_b'], 'operator.a_plus_b', ('P', 'Q'))
    c['g_scale'] = req_int(op['g_scale'], 'operator.g_scale')

    lb = req_dict(raw['lemmaB'], 'lemmaB',
                  ('kappa', 'p', 'random_depth', 'random_trials', 'seed', 'symbolic_depth'))
    c['kappa'] = parse_poly(lb['kappa'], 'lemmaB.kappa', ('n', 'k', 'a', 'b'))
    c['pB'] = parse_poly(lb['p'], 'lemmaB.p', ('n', 'n1', 'g1', 'D1', 'V1'))
    c['lb_depth'] = req_int(lb['random_depth'], 'lemmaB.random_depth', 60, PARAM_MAX)
    c['lb_trials'] = req_int(lb['random_trials'], 'lemmaB.random_trials', 1, PARAM_MAX)
    c['lb_seed'] = req_int(lb['seed'], 'lemmaB.seed')
    c['lb_sym'] = req_int(lb['symbolic_depth'], 'lemmaB.symbolic_depth', 1, 12)

    tl = req_dict(raw['tail'], 'tail', ('cD', 'cV', 'depth', 'random_trials', 'seed', 'wa', 'wb'))
    c['cD'] = parse_poly(tl['cD'], 'tail.cD', ('n', 'M'))
    c['cV'] = parse_poly(tl['cV'], 'tail.cV', ('n', 'M'))
    c['wb'] = parse_poly(tl['wb'], 'tail.wb', ('i', 'n'))
    c['wa'] = parse_poly(tl['wa'], 'tail.wa', ('k', 'n'))
    c['tl_depth'] = req_int(tl['depth'], 'tail.depth', 1, PARAM_MAX)
    c['tl_trials'] = req_int(tl['random_trials'], 'tail.random_trials', 1, PARAM_MAX)
    c['tl_seed'] = req_int(tl['seed'], 'tail.seed')

    sm = req_dict(raw['sums'], 'sums', ('F', 'check_upto', 'doubling_gap', 'renewal_series_depth', 'w'))
    c['w'] = parse_poly(sm['w'], 'sums.w', ('m',))
    c['F'] = parse_poly(sm['F'], 'sums.F', ('n',))
    c['dgap'] = parse_poly(sm['doubling_gap'], 'sums.doubling_gap', ('n',))
    c['check_upto'] = req_int(sm['check_upto'], 'sums.check_upto', 300, PARAM_MAX)
    c['series_depth'] = req_int(sm['renewal_series_depth'], 'sums.renewal_series_depth', 1, PARAM_MAX)

    parameters = (c['lb_depth'], c['lb_trials'], c['lb_seed'], c['lb_sym'],
                  c['tl_depth'], c['tl_trials'], c['tl_seed'], c['check_upto'], c['series_depth'])
    if parameters != (60, 8, 20261230, 6, 50, 8, 4242, 300, 40):
        raise SchemaError('unexpected verification parameters')

    rt = req_dict(raw['rate'], 'rate', ('gap_poly',))
    c['gap'] = parse_poly(rt['gap_poly'], 'rate.gap_poly', ('u',))

    i2 = req_dict(raw['II2'], 'II2', ('remainder_den', 'remainder_num'))
    c['II2_num'] = parse_poly(i2['remainder_num'], 'II2.remainder_num', ('x', 'p1', 'e'))
    c['II2_den'] = parse_poly(i2['remainder_den'], 'II2.remainder_den', ('x', 'p1', 'e'))

    i3 = req_dict(raw['II3'], 'II3', ('c_prime', 'remainder_x4'))
    c['II3_rem'] = parse_poly(i3['remainder_x4'], 'II3.remainder_x4', ('x', 'p2', 'p3', 'F', 'r'))
    c['II3_cp'] = parse_poly(i3['c_prime'], 'II3.c_prime', ('x', 'p2', 'p3', 'F', 'r'))

    exs = req_list(raw['examples'], 'examples', 3)
    c['ex'] = {}
    for idx, (want, e) in enumerate(zip(('E1', 'E2', 'E3'), exs)):
        ctx = 'examples[%d]' % idx
        if type(e) is not dict or e.get('name') != want:
            raise SchemaError('%s: expected example named %s' % (ctx, want))
        req_dict(e, ctx, EX_KEYS[want])
        d = {'name': want}
        d['role'] = req_str(e['role'], ctx + '.role')
        if d['role'] != ('theorem_applies', 'control_hagihara_success',
                         'trap_A_negative_but_a_negative')[idx]:
            raise SchemaError(ctx + ': wrong role')
        d['P'] = parse_rf(e['P'], ctx + '.P')
        d['Q'] = parse_rf(e['Q'], ctx + '.Q')
        for fn, spec in [(d['P'], SPEC_P), (d['Q'], SPEC_Q[want])]:
            if fn.num != spec.num or fn.den != spec.den:
                raise SchemaError(ctx + ': coefficients differ from spec')
        d['a_closed'] = parse_rf(e['a_closed'], ctx + '.a_closed')
        d['b_closed'] = parse_rf(e['b_closed'], ctx + '.b_closed')
        d['II2'] = req_bool(e['hagihara_II2_holds'], ctx + '.hagihara_II2_holds')
        d['n_start'] = req_int(e['n_start'], ctx + '.n_start')
        d['p1'] = parse_rat(e['p1'], ctx + '.p1')
        d['limx'] = parse_rat(e['x_times_Q_minus_RP_limit'], ctx + '.x_times_Q_minus_RP_limit')
        if want == 'E1':
            d['K'] = parse_rat(e['K'], ctx + '.K')
            d['Lambda'] = parse_rat(e['Lambda'], ctx + '.Lambda')
            d['cert_L'] = parse_coeff_list(e['cert_Lambda_a_minus_b'], ctx + '.cert_Lambda_a_minus_b')
            d['cert_K'] = parse_coeff_list(e['cert_a_minus_K_over_n2'], ctx + '.cert_a_minus_K_over_n2')
        if want == 'E3':
            d['A_closed'] = parse_rf(e['A_closed'], ctx + '.A_closed')
            d['limx2'] = parse_rat(e['x2_times_Q_minus_RP_limit'], ctx + '.x2_times_Q_minus_RP_limit')
        c['ex'][want] = d

    ob = req_dict(raw['orbit'], 'orbit', ('example', 'nmax', 'runs'))
    c['orbit_example'] = req_str(ob['example'], 'orbit.example')
    c['nmax'] = req_int(ob['nmax'], 'orbit.nmax', 4, PARAM_MAX)
    runs = req_list(ob['runs'], 'orbit.runs')
    initials = ((1, 1, 1), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 2, 3), (3, -1, 2))
    if len(runs) != len(initials) or c['nmax'] != 300:
        raise SchemaError('wrong orbit coverage')
    c['runs'] = []
    for j, r in enumerate(runs):
        ctx = 'orbit.runs[%d]' % j
        req_dict(r, ctx, RUN_KEYS)
        init = req_list(r['init'], ctx + '.init', 3)
        rr = {
            'init': [req_int(x, '%s.init[%d]' % (ctx, q)) for q, x in enumerate(init)],
            'num_negative': req_int(r['num_negative'], ctx + '.num_negative', 0),
            'firstV': req_int_or_null(r['first_V_negative_while_positive'],
                                      ctx + '.first_V_negative_while_positive'),
            'firstNeg': req_int_or_null(r['first_negative_after'], ctx + '.first_negative_after'),
            'sci': [req_int(x, '%s.sign_change_indices[%d]' % (ctx, q))
                    for q, x in enumerate(req_list(r['sign_change_indices'],
                                                   ctx + '.sign_change_indices'))],
        }
        if tuple(rr['init']) != initials[j]:
            raise SchemaError(ctx + ': initial vector mismatch')
        c['runs'].append(rr)
    return c


# ---------------------------------------------------------------------------
# R1 / R2
# ---------------------------------------------------------------------------

def check_R1_R2(res, cert):
    P, Q, t = X('P'), X('Q'), X('t')        # t stands for 3^n
    f0, f1, f2 = X('f0'), X('f1'), X('f2')
    f3 = f2 + P * f1 + Q * f0                # recurrence (5)
    g = [t * f0, 3 * t * f1, 9 * t * f2, 27 * t * f3]   # g(n+j) = 3^(n+j) f(n+j)

    def r1a():
        lhs = g[3]
        rhs = 3 * g[2] + 9 * P * g[1] + 27 * Q * g[0]
        return lhs == rhs, 'g(n+3) = 3g(n+2) + 9P g(n+1) + 27Q g(n) holds identically'
    res.run('R1.g_recurrence', r1a)

    A = 9 * P + 27 * Q + 2
    B = 9 * P + 3

    def r1b():
        d3 = g[3] - 3 * g[2] + 3 * g[1] - g[0]
        dg = g[1] - g[0]
        return d3 == A * g[0] + B * dg, 'Delta^3 g = (9P+27Q+2) g + (9P+3) Delta g'
    res.run('R1.delta3_identity', r1b)

    res.run('R1.file_A', lambda: (cert['op_A'] == A, 'operator.A == 9P+27Q+2 (got %r)' % cert['op_A']))
    res.run('R1.file_B', lambda: (cert['op_B'] == B, 'operator.B == 9P+3 (got %r)' % cert['op_B']))
    res.run('R1.file_g_scale', lambda: (cert['g_scale'] == 3, 'g_scale == 3 (got %d)' % cert['g_scale']))

    def r1apb():
        Pm1 = X('Pm1')                       # P(n-1), independent symbol
        Bm1 = 9 * Pm1 + 3
        a = -(A - B + Bm1)
        b = Bm1
        s = a + b
        ok = s == 1 - 27 * Q and cert['op_apb'] == s
        return ok, 'a_n + b_n = %r == operator.a_plus_b' % s
    res.run('R1.file_a_plus_b', r1apb)

    def r2():
        g0, g1, g2 = X('g0'), X('g1'), X('g2')
        Bm1 = X('Bm1')                       # B(n-1), independent symbol
        g3 = 3 * g2 + 9 * P * g1 + 27 * Q * g0   # R1
        b_n = Bm1
        b_n1 = 9 * P + 3                     # B(n)
        a_n = 1 - 27 * Q - Bm1
        V0 = g2 - 2 * g1 + g0 - b_n * g0
        V1 = g3 - 2 * g2 + g1 - b_n1 * g1
        return (V1 - V0) == -a_n * g0, 'V(n+1)-V(n) == -a_n g(n) in g(n..n+2),P(n),Q(n),B(n-1)'
    res.run('R2.V_identity', r2)


# ---------------------------------------------------------------------------
# R3 Lemma B
# ---------------------------------------------------------------------------

def kappa_spec(n, k, a, b):
    return (n - 1 - k) * b - a * (n - 2 - k) * (n - 1 - k) * Fraction(1, 2)


def p_spec(n, n1, g1, D1, V1):
    return g1 + (n - n1) * D1 + V1 * (n - n1) * (n - n1 - 1) * Fraction(1, 2)


def check_R3(res, cert):
    n, k, a, b = X('n'), X('k'), X('a'), X('b')
    kap = kappa_spec(n, k, a, b)
    res.run('R3.file_kappa', lambda: (cert['kappa'] == kap,
                                       'lemmaB.kappa == (n-1-k)b - a(n-2-k)(n-1-k)/2'))
    pp = p_spec(n, X('n1'), X('g1'), X('D1'), X('V1'))
    res.run('R3.file_p', lambda: (cert['pB'] == pp,
                                   'lemmaB.p == g1 + (n-n1)D1 + V1(n-n1)(n-n1-1)/2'))

    depth = max(64, cert['lb_depth'])
    trials = max(10, cert['lb_trials'])

    def rnd():
        rng = LCG(911382323)
        count = 0
        for tr in range(trials):
            n1 = (0, 2, 5, 11, 1)[tr % 5]
            top = n1 + depth
            av = {j: rng.rat() for j in range(n1, top + 1)}
            bv = {j: rng.rat() for j in range(n1, top + 1)}
            g1, D1, V1 = rng.rat(), rng.rat(), rng.rat()
            if tr == 0:
                g1, D1, V1 = Fraction(1), Fraction(0), Fraction(0)
            gs, Ds, Vs = {n1: g1}, {n1: D1}, {n1: V1}
            for j in range(n1, top):
                gs[j + 1] = gs[j] + Ds[j]
                Ds[j + 1] = Ds[j] + Vs[j] + bv[j] * gs[j]
                Vs[j + 1] = Vs[j] - av[j] * gs[j]
            for nn in range(n1 + 2, top + 1):
                rhs = p_spec(nn, n1, g1, D1, V1)
                for kk in range(n1, nn - 1):
                    rhs += kappa_spec(nn, kk, av[kk], bv[kk]) * gs[kk]
                if rhs != gs[nn]:
                    return False, 'mismatch trial %d n1=%d n=%d' % (tr, n1, nn)
                count += 1
        return True, '%d trials, n up to n1+%d, %d exact instances' % (trials, depth, count)
    res.run('R3.random_exact', rnd)

    sdepth = max(8, cert['lb_sym'])

    def sym():
        count = 0
        for n1 in (0, 3):
            top = n1 + sdepth
            av = {j: X('a%d' % j) for j in range(n1, top + 1)}
            bv = {j: X('b%d' % j) for j in range(n1, top + 1)}
            g1, D1, V1 = X('g1'), X('D1'), X('V1')
            gs, Ds, Vs = {n1: g1}, {n1: D1}, {n1: V1}
            for j in range(n1, top):
                gs[j + 1] = gs[j] + Ds[j]
                Ds[j + 1] = Ds[j] + Vs[j] + bv[j] * gs[j]
                Vs[j + 1] = Vs[j] - av[j] * gs[j]
            for nn in range(n1 + 2, top + 1):
                rhs = p_spec(nn, n1, g1, D1, V1)
                for kk in range(n1, nn - 1):
                    rhs = rhs + kappa_spec(nn, kk, av[kk], bv[kk]) * gs[kk]
                if rhs != gs[nn]:
                    return False, 'symbolic mismatch n1=%d n=%d' % (n1, nn)
                count += 1
        return True, 'indeterminate a_k,b_k,g1,D1,V1; n1 in {0,3}; n up to n1+%d; %d identities' % (sdepth, count)
    res.run('R3.symbolic', sym)


# ---------------------------------------------------------------------------
# R4 tail identity
# ---------------------------------------------------------------------------

def tail_rhs(nn, M, gs, Ds, Vs, av, bv):
    rhs = gs[M] - (M - nn) * Ds[M] + Vs[M] * (M - nn) * (M - nn + 1) * Fraction(1, 2)
    for i in range(nn, M):
        rhs = rhs + (i - nn + 1) * bv[i] * gs[i]
    for kk in range(nn, M):
        rhs = rhs + av[kk] * gs[kk] * (kk - nn + 1) * (kk - nn + 2) * Fraction(1, 2)
    return rhs


def check_R4(res, cert):
    n, M, i, k = X('n'), X('M'), X('i'), X('k')
    res.run('R4.file_cD', lambda: (cert['cD'] == -(M - n), 'tail.cD == -(M-n)'))
    res.run('R4.file_cV', lambda: (cert['cV'] == (M - n) * (M - n + 1) * Fraction(1, 2),
                                    'tail.cV == (M-n)(M-n+1)/2'))
    res.run('R4.file_wb', lambda: (cert['wb'] == i - n + 1, 'tail.wb == i-n+1'))
    res.run('R4.file_wa', lambda: (cert['wa'] == (k - n + 1) * (k - n + 2) * Fraction(1, 2),
                                    'tail.wa == (k-n+1)(k-n+2)/2'))

    depth = max(50, cert['tl_depth'])
    trials = max(8, cert['tl_trials'])

    def rnd():
        rng = LCG(4410317)
        count = 0
        for tr in range(trials):
            s = (0, 3, 7, 1)[tr % 4]
            top = s + depth
            av = {j: rng.rat() for j in range(s, top + 1)}
            bv = {j: rng.rat() for j in range(s, top + 1)}
            gs, Ds, Vs = {s: rng.rat()}, {s: rng.rat()}, {s: rng.rat()}
            for j in range(s, top):
                gs[j + 1] = gs[j] + Ds[j]
                Ds[j + 1] = Ds[j] + Vs[j] + bv[j] * gs[j]
                Vs[j + 1] = Vs[j] - av[j] * gs[j]
            for MM in range(s + 1, top + 1):
                for nn in range(s, MM):
                    if tail_rhs(nn, MM, gs, Ds, Vs, av, bv) != gs[nn]:
                        return False, 'mismatch trial %d n=%d M=%d' % (tr, nn, MM)
                    count += 1
        return True, '%d trials, all pairs n<M within %d steps, %d exact instances' % (trials, depth, count)
    res.run('R4.random_exact', rnd)

    def sym():
        count = 0
        for s in (0, 2):
            top = s + 6
            av = {j: X('a%d' % j) for j in range(s, top + 1)}
            bv = {j: X('b%d' % j) for j in range(s, top + 1)}
            gs, Ds, Vs = {s: X('gs')}, {s: X('Ds')}, {s: X('Vs')}
            for j in range(s, top):
                gs[j + 1] = gs[j] + Ds[j]
                Ds[j + 1] = Ds[j] + Vs[j] + bv[j] * gs[j]
                Vs[j + 1] = Vs[j] - av[j] * gs[j]
            for MM in range(s + 1, top + 1):
                for nn in range(s, MM):
                    if tail_rhs(nn, MM, gs, Ds, Vs, av, bv) != gs[nn]:
                        return False, 'symbolic mismatch s=%d n=%d M=%d' % (s, nn, MM)
                    count += 1
        return True, 'indeterminate start and a_k,b_k; s in {0,2}; %d identities' % count
    res.run('R4.symbolic', sym)


# ---------------------------------------------------------------------------
# R5 sums, R6 rate
# ---------------------------------------------------------------------------

def check_R5_R6(res, cert):
    m, n, y, u = X('m'), X('n'), X('y'), X('u')
    w = (m + 1) * (m + 2) * Fraction(1, 2)
    F = (n + 1) * (n + 2) * (n + 3) * Fraction(1, 6)
    res.run('R5.file_w', lambda: (cert['w'] == w, 'sums.w == (m+1)(m+2)/2'))
    res.run('R5.file_F', lambda: (cert['F'] == F, 'sums.F == (n+1)(n+2)(n+3)/6'))

    def tele():
        wn = w.subst({'m': n})
        step = F - F.subst({'n': n - 1})
        base = F.evaluate({'n': 0}) == w.evaluate({'m': 0})
        return step == wn and base, 'F(n)-F(n-1) == w(n) as polynomials and F(0) == w(0) == 1 (induction)'
    res.run('R5.sum_identity_poly', tele)

    upto = max(300, cert['check_upto'])

    def num():
        acc = Fraction(0)
        for nn in range(0, upto + 1):
            acc += Fraction((nn + 1) * (nn + 2), 2)
            if acc != Fraction((nn + 1) * (nn + 2) * (nn + 3), 6):
                return False, 'mismatch at n=%d' % nn
        return True, 'sum_{m<=n} w(m) == (n+1)(n+2)(n+3)/6 for 0 <= n <= %d' % upto
    res.run('R5.sum_numeric', num)

    def dg():
        gap = (n + 1) * (n + 2) * (n + 3) - n ** 3
        target = 6 * n ** 2 + 11 * n + 6
        return gap == target and cert['dgap'] == gap, '(n+1)(n+2)(n+3)-n^3 == 6n^2+11n+6 == sums.doubling_gap'
    res.run('R5.doubling_gap', dg)

    L = max(60, cert['series_depth'])

    def gf():
        series = Poly.from_coeffs([Fraction((j + 1) * (j + 2), 2) for j in range(L + 1)], 'y')
        prod = ((1 - y) ** 3 * series).coeff_list('y')
        ok = prod[0] == 1 and all(prod[j] == 0 for j in range(1, L + 1))
        return ok, '(1-y)^3 * sum_{m<=%d} w(m) y^m == 1 + O(y^%d)' % (L, L + 1)
    res.run('R5.generating_function', gf)

    gap = (1 - u ** 3) - (1 - u) ** 3
    res.run('R6.file_gap_poly', lambda: (cert['gap'] == gap and gap == 3 * u - 3 * u ** 2,
                                          '(1-u^3)-(1-u)^3 == 3u-3u^2 == rate.gap_poly'))

    def ineq():
        fact = gap == 3 * u * (1 - u)
        samples = [Fraction(1, 7), Fraction(1, 2), Fraction(9, 10), Fraction(999, 1000), Fraction(1, 1000)]
        inst = all((1 - s) ** 3 < 1 - s ** 3 for s in samples)
        return fact and inst, ('gap == 3u(1-u) > 0 for 0<u<1; u=K0^(1/3) maps (0,1) onto (0,1) '
                               'monotonically, so (1-K0^(1/3))^3 < 1-K0; exact spot checks on %d u' % len(samples))
    res.run('R6.strict_inequality', ineq)


# ---------------------------------------------------------------------------
# R7 / R8
# ---------------------------------------------------------------------------

def check_R7_R8(res, cert):
    x, p1, e = X('x'), X('p1'), X('e')
    xm1 = x - 1
    P_shift = RF(C(Fraction(-1, 3))) + RF(p1, xm1) + RF(e, xm1 * xm1)   # P(x-1), e = E(x-1)
    RP = RF(C(Fraction(1, 27))) - RF(p1, 3 * x)
    lhs = 1 - 27 * RP - (9 * P_shift + 3)
    num0 = -9 * p1 * x + 9 * p1 - 9 * e * x
    den0 = x * (x - 1) ** 2

    res.run('R7.identity', lambda: (lhs == RF(num0, den0),
                                     '1-27R_P(x)-(9P(x-1)+3) == (-9p1x+9p1-9ex)/(x(x-1)^2)'))
    res.run('R7.file_num_den', lambda: (cert['II2_num'] == num0 and cert['II2_den'] == den0
                                        and RF(cert['II2_num'], cert['II2_den']) == lhs,
                                        'II2.remainder_num/den equal the derived numerator/denominator exactly'))

    def order():
        dn = cert['II2_num'].deg('x')
        dd = cert['II2_den'].deg('x')
        lc_den = cert['II2_den'].coeff('x', dd)
        return dd - dn == 2 and lc_den == 1, ('deg_x num = %d, deg_x den = %d (monic): O(x^-2) '
                                               'provided p1 and e = E(x-1) stay bounded' % (dn, dd))
    res.run('R7.order_x^-2', order)

    x, p2, p3, Fs, r = X('x'), X('p2'), X('p3'), X('F'), X('r')
    P = RF(C(Fraction(-1, 3))) + RF(p2, x ** 2) + RF(p3, x ** 3) + RF(Fs, x ** 4)
    c = (p2 + p3) * Fraction(1, 3) + 2 * r * Fraction(1, 27)
    RP3 = RF(C(Fraction(1, 27))) - RF(p2, 3 * x ** 2) - RF(c, x ** 3)
    expr = RF(x ** 4) * (27 * RP3 - 1 + 9 * (P + RF(C(Fraction(1, 3)))))
    rem = (-9 * p2 - 2 * r) * x + 9 * Fs
    cprime = 9 * p2 + 2 * r
    res.run('R8.identity', lambda: (expr == RF(rem), 'x^4(27R_P-1+9(P+1/3)) == (-9p2-2r)x + 9F'))
    res.run('R8.file_remainder_x4', lambda: (cert['II3_rem'] == rem, 'II3.remainder_x4 == (-9p2-2r)x + 9F'))
    res.run('R8.file_c_prime', lambda: (cert['II3_cp'] == cprime
                                         and cert['II3_rem'].coeff('x', 1) == -cprime,
                                         "II3.c_prime == 9p2+2r and x-coefficient of remainder == -c'"))

    def shifted():
        # Informational: the a_n-type quantity uses P(x-1), not P(x).
        Pm = P.subst({'x': x - 1})
        h = 1 - 27 * RP3 - (9 * Pm + 3)
        dn, dd = h.num.deg('x'), h.den.deg('x')
        lead = h.num.coeff('x', dn)
        lden = h.den.coeff('x', dd)
        ok = dd - dn == 3 and lead == (2 * r - 9 * p2) * lden
        return ok, ('NOTE with the shift used by a_n, x^3(1-27R_P(x)-9P(x-1)-3) -> 2r-9p2, '
                    'i.e. not -(9p2+2r); R8 as stated uses unshifted P(x)')
    res.run('R8.shifted_variant_note', shifted)


# ---------------------------------------------------------------------------
# R9 examples
# ---------------------------------------------------------------------------

def rf_from_lists(num, den):
    return RF(Poly.from_coeffs([Fraction(v) for v in num], 'x'),
              Poly.from_coeffs([Fraction(v) for v in den], 'x'))


SPEC_P = rf_from_lists([2, -1], [3, 3])                              # (2-x)/(3x+3)
SPEC_Q = {
    'E1': rf_from_lists([-53, 2], [27, 54]),                         # (2x-53)/(54x+27)
    'E2': rf_from_lists([-53, 18], [27, 486]),                       # (18x-53)/(486x+27)
    'E3': rf_from_lists([-9, -7, 1], [27, 54, 27]),                  # (x^2-7x-9)/(27x^2+54x+27)
}


def check_R9(res, cert):
    x = X('x')
    for name in ('E1', 'E2', 'E3'):
        ex = cert['ex'][name]
        pre = 'R9.%s.' % name
        P = SPEC_P
        Q = SPEC_Q[name]
        res.run(pre + 'P_Q_match_spec', lambda: (ex['P'] == P and ex['Q'] == Q,
                                                 'file P, Q equal the spec rational functions'))

        def poles():
            out = []
            ok = True
            for lab, poly in (('den P', P.den), ('den Q', Q.den), ('num Q', Q.num)):
                good, wit, ncand = nonvanishing_on_N(poly.coeff_list('x'))
                ok = ok and good
                out.append('%s: %s' % (lab, 'no root in N (%d RRT candidates)' % ncand if good
                                       else 'ROOT at %s' % wit))
            return ok, '; '.join(out)
        res.run(pre + 'no_poles_Q_nonzero_on_N', poles)

        bn = 9 * P.subst({'x': x - 1}) + 3          # b_n = B(n-1), variable x = n
        an = 1 - 27 * Q - bn
        res.run(pre + 'b_closed', lambda: (bn == ex['b_closed'], 'b_n == 9P(n-1)+3 == file b_closed'))
        res.run(pre + 'a_closed', lambda: (an == ex['a_closed'], 'a_n == 1-27Q(n)-b_n == file a_closed'))

        def p1chk():
            lim0 = limit_times_xpow(P + RF(C(Fraction(1, 3))), 0)
            lim1 = limit_times_xpow(P + RF(C(Fraction(1, 3))), 1)
            ok = lim0 == 0 and lim1 is not None and lim1 == ex['p1']
            return ok, 'lim P = -1/3 and lim x(P+1/3) = %s (file %s)' % (lim1, fstr(ex['p1']))
        res.run(pre + 'p1', p1chk)

        p1 = limit_times_xpow(P + RF(C(Fraction(1, 3))), 1)
        RP = RF(C(Fraction(1, 27))) - RF(C(p1), 3 * x)
        h = Q - RP

        def limx():
            l1 = limit_times_xpow(h, 1)
            return l1 is not None and l1 == ex['limx'], 'lim x(Q-R_P) = %s (file %s)' % (l1, fstr(ex['limx']))
        res.run(pre + 'limit_x', limx)

        if name == 'E3':
            def limx2():
                l2 = limit_times_xpow(h, 2)
                return l2 is not None and l2 == ex['limx2'], 'lim x^2(Q-R_P) = %s (file %s)' % (l2, fstr(ex['limx2']))
            res.run(pre + 'limit_x2', limx2)

        def hag():
            hn = trim(h.num.coeff_list('x'))
            hd = trim(h.den.coeff_list('x'))
            if not hn:
                holds = True
                why = 'Q == R_P'
            else:
                d = (len(hn) - 1) - (len(hd) - 1)
                if d <= -2:
                    holds = True
                    why = 'Q-R_P = O(x^-2)'
                else:
                    s = sign(hn[-1]) * sign(hd[-1])
                    holds = s > 0
                    why = 'Q-R_P ~ c x^%d with sign %d' % (d, s)
            # Q, R_P have no poles for n >= 1, so "eventually" is equivalent to "for all n >= 1".
            return holds == ex['II2'], '%s => II2 holds = %s (file %s)' % (why, holds, ex['II2'])
        res.run(pre + 'hagihara_II2_flag', hag)

        res.run(pre + 'n_start', lambda: (ex['n_start'] == 1, 'n_start == 1'))

        if name == 'E1':
            def bnn():
                ok, N, D = positivity_certificate(bn, strict=True)
                return ok, 'b_n = N/D in m=n-1, N=%s D=%s, nonneg coeffs, positive constants => b_n > 0' % (clist(N), clist(D))
            res.run(pre + 'b_nonneg_all_n', bnn)
            res.run(pre + 'b_to_zero', lambda: (limit_times_xpow(bn, 0) == 0, 'lim b_n = 0'))

            def apos():
                ok, N, D = positivity_certificate(an, strict=True)
                return ok, 'a_n in m: N=%s D=%s => a_n > 0 for all n >= 1' % (clist(N), clist(D))
            res.run(pre + 'a_pos_all_n', apos)
            res.run(pre + 'Lambda_K_values', lambda: (ex['Lambda'] == 1 and ex['K'] == 1,
                                                     'Lambda == 1 and K == 1'))
            for lab, expr, key, strict in (
                    ('cert_Lambda_a_minus_b', ex['Lambda'] * an - bn, 'cert_L', False),
                    ('cert_a_minus_K_over_n2', an - RF(C(ex['K']), x ** 2), 'cert_K', False)):
                def certchk(expr=expr, key=key, strict=strict):
                    cert_c = trim(ex[key])
                    nonneg = bool(cert_c) and all(v >= 0 for v in cert_c)
                    # lowest-terms form in m = n-1, denominator monic
                    em = expr.subst({'x': X('m') + 1})
                    Nr, Dr = reduce_univariate(RF(em.num.subst({'m': X('x')}), em.den.subst({'m': X('x')})), 'x')
                    dpos = all(v >= 0 for v in Dr) and Dr[0] > 0
                    # cert must equal the canonical primitive integer form of Nr
                    # (content 1, positive leading coefficient; Nr's sign kept, so
                    # a negative numerator cannot be certified).
                    prim = primitive_form(Nr)
                    exact = bool(prim) and prim[-1] > 0 and cert_c == [Fraction(v) for v in prim]
                    valid, _, _ = positivity_certificate(expr, strict=strict)
                    ok = nonneg and dpos and exact and valid
                    return ok, ('reduced numerator in m = %s over monic %s (positive on m>=0); '
                                'primitive form %s; file %s; nonneg coeffs => >= 0 for all n >= 1'
                                % (clist(Nr), clist(Dr), clist(prim), clist(cert_c)))
                res.run(pre + lab, certchk)
        if name == 'E2':
            def aneg():
                ok, N, D = positivity_certificate(-an, strict=True)
                return ok, '-a_n in m: N=%s D=%s => a_n < 0 for all n >= 1' % (clist(N), clist(D))
            res.run(pre + 'a_neg_all_n', aneg)
        if name == 'E3':
            A = 9 * P + 27 * Q + 2
            res.run(pre + 'A_closed', lambda: (A == ex['A_closed'] and A == RF(C(-1), (x + 1) ** 2),
                                               '9P+27Q+2 == -1/(x+1)^2 == file A_closed'))

            def Aneg():
                ok, N, D = positivity_certificate(-A, strict=True, offset=0)
                return ok, '-A at x=m>=0: N=%s D=%s => A(n) < 0 for all n >= 0' % (clist(N), clist(D))
            res.run(pre + 'A_negative', Aneg)

            def aneg3():
                ok, N, D = positivity_certificate(-an, strict=True)
                return ok, '-a_n in m: N=%s D=%s => a_n < 0 for all n >= 1' % (clist(N), clist(D))
            res.run(pre + 'a_neg_all_n', aneg3)


# ---------------------------------------------------------------------------
# R10 orbits (and R1 numeric cross-check)
# ---------------------------------------------------------------------------

def rf_value(rf, n):
    return rf.num.evaluate({'x': n}) * inv(rf.den.evaluate({'x': n}))


def check_R10(res, cert):
    P = SPEC_P
    Q = SPEC_Q['E1']
    nmax = cert['nmax']
    res.run('R10.params', lambda: (nmax == 300 and cert['orbit_example'] == 'E1',
                                   'orbit.nmax == 300 and orbit.example == E1'))
    Pv = [rf_value(P, j) for j in range(nmax)]
    Qv = [rf_value(Q, j) for j in range(nmax)]
    bv = {j: 9 * rf_value(P, j - 1) + 3 for j in range(1, nmax)}

    def orbit_f(init):
        f = [Fraction(v) for v in init]
        while len(f) < nmax:
            j = len(f) - 3
            f.append(f[j + 2] + Pv[j] * f[j + 1] + Qv[j] * f[j])
        return f

    def r1num():
        for init in ([1, 1, 1], [3, -1, 2]):
            f = orbit_f(init)
            g = [Fraction(3) ** j * f[j] for j in range(3)]
            while len(g) < nmax:
                j = len(g) - 3
                g.append(3 * g[j + 2] + 9 * Pv[j] * g[j + 1] + 27 * Qv[j] * g[j])
            if any(g[j] != 3 ** j * f[j] for j in range(nmax)):
                return False, 'g recurrence disagrees with 3^n f(n)'
        return True, 'E1: g via R1 recurrence == 3^n f(n) for n < %d (2 orbits)' % nmax
    res.run('R1.numeric_E1_orbit', r1num)

    for idx, run in enumerate(cert['runs']):
        pre = 'R10.run%d%s.' % (idx, tuple(run['init']))
        pre = pre.replace(' ', '')
        f = orbit_f(run['init'])
        g = [3 ** j * f[j] for j in range(nmax)]
        sg = [sign(v) for v in f]
        sci = [j for j in range(1, nmax) if sg[j] != sg[j - 1]]
        nneg = sum(1 for v in f if v < 0)
        fv = None
        for nn in range(1, nmax - 2):
            if g[nn] <= 0:
                break                               # positivity of g(1..n) fails from here on
            V = g[nn + 2] - 2 * g[nn + 1] + g[nn] - bv[nn] * g[nn]
            if V < 0:
                fv = nn
                break
        fneg = None
        if fv is not None:
            for nn in range(fv, nmax):
                if g[nn] < 0:
                    fneg = nn
                    break
        res.add(pre + 'len', len(f) == nmax, '%d exact values f(0..%d)' % (len(f), nmax - 1))
        res.add(pre + 'sign_change_indices', sci == run['sci'],
                '%d changes, computed %s' % (len(sci), sci if sci != run['sci'] else 'match'))
        res.add(pre + 'num_negative', nneg == run['num_negative'],
                'computed %d, file %d' % (nneg, run['num_negative']))
        res.add(pre + 'first_V_negative_while_positive', fv == run['firstV'],
                'computed %s, file %s' % (fv, run['firstV']))
        res.add(pre + 'first_negative_after', fneg == run['firstNeg'],
                'computed %s, file %s' % (fneg, run['firstNeg']))

    def cas():
        units = ([1, 0, 0], [0, 1, 0], [0, 0, 1])
        gs = []
        for u in units:
            f = orbit_f(u)
            gs.append([3 ** j * f[j] for j in range(nmax)])

        def W(nn):
            m = [[gs[i][nn + j] for j in range(3)] for i in range(3)]
            return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
                    - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
                    + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))
        Ws = [W(nn) for nn in range(nmax - 2)]
        if Ws[0] != 27:
            return False, 'W(0) = %s != 27' % Ws[0]
        for nn in range(0, nmax - 3):
            if Ws[nn + 1] != 27 * Qv[nn] * Ws[nn]:
                return False, 'W(n+1) != 27Q(n)W(n) at n=%d' % nn
            if Ws[nn] == 0:
                return False, 'W vanishes at n=%d' % nn
        return True, 'W(n+1) == 27Q(n)W(n) for 0 <= n <= %d, W(0) = 27, W never 0' % (nmax - 4)
    res.run('R10.casoratian', cas)


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

def main(argv):
    res = Results()
    problems = self_audit()
    res.add('PRE.self_audit', not problems, '; '.join(problems) if problems else
            'no float constants, no / or //, no assert, no float/eval/exec, stdlib imports only')
    if problems:
        print('FAILED: self audit')
        return 1
    if len(argv) > 2:
        print('FAIL usage: independent_recheck.py [certificate.json]')
        return 1
    here = os.path.dirname(os.path.abspath(__file__))
    path = argv[1] if len(argv) == 2 else os.path.join(here, 'cert', 'wave2_certificate.json')
    try:
        raw = load_json_strict(path)
    except (SchemaError, OSError) as exc:
        res.add('PRE.json_parse', False, str(exc) if isinstance(exc, SchemaError) else 'cannot read file')
        print('FAILED: certificate could not be parsed')
        return 1
    res.add('PRE.json_parse', True, 'strict parse OK')
    try:
        cert = parse_certificate(raw)
    except SchemaError as exc:
        res.add('PRE.schema', False, str(exc))
        print('FAILED: certificate schema invalid')
        return 1
    res.add('PRE.schema', True, 'exact key sets, types and rational formats validated')

    check_R1_R2(res, cert)
    check_R3(res, cert)
    check_R4(res, cert)
    check_R5_R6(res, cert)
    check_R7_R8(res, cert)
    check_R9(res, cert)
    check_R10(res, cert)

    nfail = sum(1 for _, ok in res.rows if not ok)
    if nfail:
        print('FAILED: %d of %d checks failed' % (nfail, len(res.rows)))
        return 1
    print('ALL CHECKS PASS (%d checks)' % len(res.rows))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
