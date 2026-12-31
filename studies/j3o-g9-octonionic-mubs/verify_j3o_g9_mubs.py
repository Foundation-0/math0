#!/usr/bin/env python3
"""verify_j3o_g9_mubs.py -- exact, pure-stdlib certificate for a study of the Albert algebra J3(O):

  R    reduction to a slice, factorisation of Q8, the sharp bound |Q8| <= 4/27 (self-contained)
  M T  thirteen mutually unbiased Jordan frames, Z3^3 grading, determinant law
  S V  stabilisers under each labelling convention, 4th-frame moduli
  G N  Glennie's s-identities G8, G9, their pairings and norms
  U    low-degree uniqueness of Q8 and the counterexample without degree restriction
  C F  coordinate-free expressions of Q8, F4 invariant dimensions

Conventions: X = (d1,d2,d3 | x1,x2,x3), x1 = X23, x2 = X31, x3 = X12; P(X,Y) = XY + YX = 2 XoY;
<X,Y> = tr(XoY); Q8(A,B,C) = <C, (U_B U_A - U_A U_B) U_C (AoB)>.
G8, G9 are in McCrimmon's normalisation ({x,y} = xy+yx, {x,y,z} = xyz+zyx, U_{x,y}z = {x,z,y}).
Arithmetic: int, Fraction, integer polynomials, Q(sqrt3, i), Q(sqrt2329) and its square-root extensions, and
residues mod the prime 2^61-1 (only as LOWER bounds of ranks).  No division operator is used.
Every check is a recorded CHECK(name, condition, detail, n), n = number of items it visited.  The run is compared
with the literal table EXPECTED_CHECKS: a missing, extra, repeated, reordered or shortened check fails the run.
Exit code 0 iff every check passes AND the table is matched exactly.
Options (strict argparse: unknown flags, unknown section names or repeated --only exit with code 2):
--json FILE, --failfast, --jobs N, --only PART.  A partial --only run is marked "partial_run": true and
"full_certificate": false in the JSON report, so it can never masquerade as a full certificate.
"""
import argparse
import ast
import io
import itertools
import json
import multiprocessing
import sys
import tokenize
from fractions import Fraction as F

RESULTS = []
FAILFAST = False                                  # set from the parsed arguments in main()
QUIET = False


def show(r):
    print(("PASS " if r["pass"] else "FAIL ") + r["check"] + " [n=%d]" % r["n"] + ("  -- " + r["detail"] if r["detail"] else ""))


def emit(code):
    n = sum(r["pass"] for r in RESULTS)
    print("SUMMARY %d/%d checks passed, %d failed" % (n, len(RESULTS), len(RESULTS) - n))
    sys.exit(code)


def CHECK(name, cond, detail="", n=1):
    ok = cond is True
    RESULTS.append({"check": name, "pass": ok, "n": n, "detail": str(detail)})
    if not QUIET:
        show(RESULTS[-1])
    if not ok and FAILFAST:
        emit(1)
    return ok


def manifest_problems(got, expected):
    """compare the recorded (name, n, pass) sequence with the fixed (name, n) table"""
    out = []
    names, want = [g[0] for g in got], [e[0] for e in expected]
    out += ["missing " + w for w in want if w not in names]
    out += ["unexpected " + g for g in names if g not in want]
    out += ["repeated " + g for g in sorted(set(names)) if names.count(g) > 1]
    out += ["count of %s is %d, not %d" % (g[0], g[1], dict(expected)[g[0]]) for g in got
            if g[0] in want and g[1] != dict(expected)[g[0]]]
    out += ["failed " + g[0] for g in got if g[2] is not True]
    if not out and names != want:
        out.append("order differs from the table")
    return out


# ------------------------------------------------------------------ integer polynomials
BITS = 5                                   # exponents 0..31 per variable, packed in one int


class Poly:
    __slots__ = ("t",)

    def __init__(self, t=None):
        self.t = t if t is not None else {}

    @staticmethod
    def lift(x):
        if isinstance(x, Poly):
            return x
        return Poly({0: x}) if x != 0 else Poly()

    @staticmethod
    def var(n):
        return Poly({1 << (BITS * n): 1})

    def __add__(self, o):
        r = dict(self.t)
        for k, v in Poly.lift(o).t.items():
            r[k] = r.get(k, 0) + v
        return Poly({k: v for k, v in r.items() if v != 0})

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.t.items()})

    def __sub__(self, o):
        return self + (-Poly.lift(o))

    def __rsub__(self, o):
        return Poly.lift(o) - self

    def __mul__(self, o):
        if not isinstance(o, Poly):
            return Poly({k: v * o for k, v in self.t.items()} if o != 0 else {})
        r = {}
        for k, v in self.t.items():
            for l, w in o.t.items():
                r[k + l] = r.get(k + l, 0) + v * w
        return Poly({k: v for k, v in r.items() if v != 0})

    __rmul__ = __mul__

    def __eq__(self, o):
        return self.t == Poly.lift(o).t

    __hash__ = None

    def diff(self, n):
        r = {}
        for k, v in self.t.items():
            e = (k >> (BITS * n)) & 31
            if e:
                r[k - (1 << (BITS * n))] = v * e
        return Poly(r)

    def at(self, point):
        r = 0
        for k, v in self.t.items():
            m = v
            for n, p in enumerate(point):
                for _ in range((k >> (BITS * n)) & 31):
                    m = p * m
            r = m + r
        return r


# ------------------------------------------------------------------ Q(sqrt3, i)
class K:
    """a + b r3 + c i + d r3 i ; basis index bits: 1 = sqrt3, 2 = i"""
    __slots__ = ("c",)
    SCALE = (1, 3, -1, -3)

    def __init__(self, *c):
        self.c = tuple(c) + (0,) * (4 - len(c))

    @staticmethod
    def lift(x):
        return x if isinstance(x, K) else K(x)

    def __add__(self, o):
        return K(*[a + b for a, b in zip(self.c, K.lift(o).c)])

    __radd__ = __add__

    def __neg__(self):
        return K(*[-a for a in self.c])

    def __sub__(self, o):
        return self + (-K.lift(o))

    def __rsub__(self, o):
        return K.lift(o) - self

    def __mul__(self, o):
        o = K.lift(o).c
        r = [0, 0, 0, 0]
        for m, a in enumerate(self.c):
            if a:
                for n, b in enumerate(o):
                    if b:
                        r[m ^ n] += K.SCALE[m & n] * a * b
        return K(*r)

    __rmul__ = __mul__

    def __eq__(self, o):
        return self.c == K.lift(o).c

    __hash__ = None

    def bar(self):
        return K(self.c[0], self.c[1], -self.c[2], -self.c[3])

    def inv(self):
        n = (self * self.bar()).c               # a + b sqrt3, real and nonzero
        q = F(n[0] * n[0] - 3 * n[1] * n[1])
        i = F(q.denominator, q.numerator)
        return self.bar() * K(n[0] * i, -n[1] * i)


OM = K(F(-1, 2), 0, 0, F(1, 2))                 # exp(2 pi i / 3)


class S:
    """a + b sqrt(2329) with exact sign"""
    __slots__ = ("a", "b")
    D = 2329

    def __init__(self, a, b=0):
        self.a, self.b = a, b

    @staticmethod
    def lift(x):
        return x if isinstance(x, S) else S(x)

    def __add__(self, o):
        o = S.lift(o)
        return S(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __neg__(self):
        return S(-self.a, -self.b)

    def __sub__(self, o):
        return self + (-S.lift(o))

    def __rsub__(self, o):
        return S.lift(o) - self

    def __mul__(self, o):
        o = S.lift(o)
        return S(self.a * o.a + S.D * self.b * o.b, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__

    def __eq__(self, o):
        o = S.lift(o)
        return self.a == o.a and self.b == o.b

    __hash__ = None

    def sign(self):
        sa, sb = (self.a > 0) - (self.a < 0), (self.b > 0) - (self.b < 0)
        if sa == sb or sb == 0:
            return sa
        if sa == 0:
            return sb
        return sa if self.a * self.a > S.D * self.b * self.b else sb


# ------------------------------------------------------------------ octonions (Cayley-Dickson)
def cj(k):
    return 1 if k == 0 else -1


def cd(n, i, j):
    """e_i e_j = s e_k ; doubling (a,b)(c,d) = (ac - d* b, da + b c*)"""
    if n == 1:
        return 1, 0
    h = n // 2
    if i < h and j < h:
        return cd(h, i, j)
    if i < h:
        s, k = cd(h, j - h, i)
        return s, k + h
    if j < h:
        s, k = cd(h, i - h, j)
        return s * cj(j), k + h
    s, k = cd(h, j - h, i - h)
    return -s * cj(j - h), k


OT = [[cd(8, i, j) for j in range(8)] for i in range(8)]


def omul(x, y):
    r = [0] * 8
    for i in range(8):
        if not (x[i] == 0):
            for j in range(8):
                if not (y[j] == 0):
                    s, k = OT[i][j]
                    r[k] = r[k] + x[i] * y[j] * s
    return r


def oconj(x):
    return [x[0]] + [-t for t in x[1:]]


def dot(x, y):
    r = 0
    for a, b in zip(x, y):
        r = r + a * b
    return r


def veq(x, y):
    return len(x) == len(y) and all(a == b for a, b in zip(x, y))


# ------------------------------------------------------------------ J3(O)
OFF = {1: 3, 2: 11, 3: 19}
ADJ = {1: (1, 2), 2: (2, 0), 3: (0, 1)}
CYC = ((1, 2, 3), (2, 3, 1), (3, 1, 2))
METRIC = [1] * 3 + [2] * 24                 # <X,Y> = tr(XoY)
ID = [1, 1, 1] + [0] * 24


def build_table():
    tab = {}

    def put(i, j, k, c):
        tab[(i, j, k)] = tab.get((i, j, k), 0) + c
    for i in range(3):
        put(i, i, i, 2)
    for s in OFF:
        for e in range(8):
            u = OFF[s] + e
            for d in ADJ[s]:
                put(d, u, u, 1)
                put(u, d, u, 1)
                put(u, u, d, 2)
    for a, b, c in CYC:                     # slot c receives conj(x_a y_b + y_a x_b)
        for i in range(8):
            for j in range(8):
                s, k = OT[i][j]
                s = s * cj(k)
                put(OFF[a] + i, OFF[b] + j, OFF[c] + k, s)
                put(OFF[b] + j, OFF[a] + i, OFF[c] + k, s)
    rows = [[] for _ in range(27)]
    for (i, j, k), c in tab.items():
        rows[i].append((j, k, c))
    return rows


ROWS = build_table()


def P_poly(x, y):
    acc = [{} for _ in range(27)]
    ys = [list(Poly.lift(t).t.items()) for t in y]
    for i in range(27):
        xi = Poly.lift(x[i]).t
        if not xi:
            continue
        for j, k, c in ROWS[i]:
            if ys[j]:
                r = acc[k]
                get = r.get
                for m, v in xi.items():
                    v = v * c
                    for l, w in ys[j]:
                        r[m + l] = get(m + l, 0) + v * w
    return [Poly({m: v for m, v in r.items() if v != 0}) for r in acc]


def P(x, y):
    if isinstance(x, Word):
        return x * y + y * x
    if isinstance(x, HM):
        return x.anti(y)
    if any(isinstance(t, Poly) for t in x) or any(isinstance(t, Poly) for t in y):
        return P_poly(x, y)
    r = [0] * 27
    nz = [not (t == 0) for t in y]
    for i in range(27):
        xi = x[i]
        if xi == 0:
            continue
        for j, k, c in ROWS[i]:
            if nz[j]:
                t = xi * y[j]
                r[k] = r[k] + (t if c == 1 else t * c)
    return r


def add(x, y, c=1):
    if isinstance(x, (Word, HM)):
        return x + y * c
    return [a + b * c for a, b in zip(x, y)]


def scal(c, x):
    return x * c if isinstance(x, (Word, HM)) else [a * c for a in x]


def ip(x, y):
    r = 0
    for a, b, g in zip(x, y, METRIC):
        if not (a == 0 or b == 0):
            r = r + a * b * g
    return r


def tr(x):
    return x[0] + x[1] + x[2]


def E(i):
    return [1 if k == i else 0 for k in range(27)]


# ---------------- everything below is written in terms of the Jordan product P alone, so the SAME
# ---------------- code runs on J3(O), on the free associative algebra and on H_n(R,C,H)
def U4(x, y):
    """4 U_x y"""
    return add(scal(2, P(x, P(x, y))), P(P(x, x), y), -1)


def U2(x, z, y):
    """2 U_{x,z} y = 2 {x,y,z}"""
    return add(add(P(x, P(z, y)), P(z, P(x, y))), P(P(x, z), y), -1)


def H8x128(x, y, z):
    """128 H8,  H8 = {U_x U_y z, z, {x,y}} - U_x U_y U_z {x,y}.
    Scale: the raw integer vector is 128 * H8_std (standard X o Y = (XY+YX)/2 convention, the one used by the
    companion scalar study and its controls) and equally 64 * H8_McCrimmon (McCrimmon {x,y} = xy+yx = 2(X o Y)
    doubled convention).  Divide by 128 for the standard scale, by 64 for the McCrimmon scale."""
    w = P(x, y)
    return add(scal(2, U2(U4(x, U4(y, z)), w, z)), U4(x, U4(y, U4(z, w))), -1)


def G8x128(x, y, z):
    """128 G8 = H8x128(x,y,z) - H8x128(y,x,z).  Scale: raw vector = 128 * G8_std (standard, = grad_C Q8)
    = 64 * G8_McCrimmon (= 2 * G8_std).  So <G8x128,C> = 3 * Q128 (standard <G8_std,C> = 3 Q8 after /128;
    McCrimmon <G8_McCrimmon,C> = 6 Q8 after /64)."""
    return add(H8x128(x, y, z), H8x128(y, x, z), -1)


def H9x128(x, y, z):
    """128 H9,  H9 = {U_x z, U_{y,x} U_z y^2} - U_x U_z U_{x,y} U_y z"""
    return add(scal(2, P(U4(x, z), U2(y, x, U4(z, P(y, y))))), U4(x, U4(z, U2(x, y, U4(y, z)))), -1)


def G9x128(x, y, z):
    return add(H9x128(x, y, z), H9x128(y, x, z), -1)


def Q128(a, b, c):
    """128 Q8, using self-adjointness of U"""
    return ip(add(U4(a, U4(b, c)), U4(b, U4(a, c)), -1), U4(c, P(a, b)))


def grad128(a, b, c):
    """trace-form gradient of 128 Q8 in its third slot"""
    def m(t):
        return add(U4(b, U4(a, t)), U4(a, U4(b, t)), -1)
    w = P(a, b)
    z = scal(-1, m(c))
    g = add(m(U4(c, w)), P(z, P(c, w)), 2)
    g = add(g, P(P(c, z), w), 2)
    return add(g, P(c, P(z, w)), -2)


# ------------------------------------------------------------------ special models
class Word:
    """free associative algebra Z<x,y,z>"""

    def __init__(self, t):
        self.t = {k: v for k, v in t.items() if v}

    def __add__(self, o):
        r = dict(self.t)
        for k, v in o.t.items():
            r[k] = r.get(k, 0) + v
        return Word(r)

    def __mul__(self, o):
        if isinstance(o, int):
            return Word({k: v * o for k, v in self.t.items()})
        r = {}
        for k, v in self.t.items():
            for l, w in o.t.items():
                r[k + l] = r.get(k + l, 0) + v * w
        return Word(r)


class HM:
    """n x n quaternion (octonion-table indices 0..3) matrices, entries as 4-lists"""

    def __init__(self, m):
        self.m = m

    def __add__(self, o):
        return HM([[[a + b for a, b in zip(p, q)] for p, q in zip(r, s)] for r, s in zip(self.m, o.m)])

    def __mul__(self, c):
        return HM([[[a * c for a in p] for p in r] for r in self.m])

    def matmul(self, o):
        n = len(self.m)
        z = [[[0] * 4 for _ in range(n)] for _ in range(n)]
        for i in range(n):
            for j in range(n):
                for k in range(n):
                    for p, a in enumerate(self.m[i][k]):
                        if a:
                            for q, b in enumerate(o.m[k][j]):
                                s, t = OT[p][q]
                                z[i][j][t] += s * a * b
        return HM(z)

    def anti(self, o):
        return self.matmul(o) + o.matmul(self)

    def zero(self):
        return all(a == 0 for r in self.m for p in r for a in p)


# ------------------------------------------------------------------ exact linear algebra
def rank(rows, inv):
    piv = {}
    for x in rows:
        row = {k: v for k, v in enumerate(x) if not (v == 0)}
        while row:
            c = min(row)
            if c not in piv:
                f = inv(row[c])
                piv[c] = {k: v * f for k, v in row.items()}
                break
            f = row[c]
            for k, v in piv[c].items():
                t = row.get(k, 0) - f * v
                if t == 0:
                    row.pop(k, None)
                else:
                    row[k] = t
    return len(piv)


def rank_k(rows):
    return rank([[K.lift(v) for v in r] for r in rows], lambda v: K.lift(v).inv())


def det3(p):
    return sum(p[0][i] * (p[1][(i + 1) % 3] * p[2][(i + 2) % 3] - p[1][(i + 2) % 3] * p[2][(i + 1) % 3]) for i in range(3))


class LCG:
    def __init__(self, s):
        self.s = s

    def z(self, m=3):
        self.s = (self.s * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        return (self.s >> 33) % (2 * m + 1) - m

    def vec(self, n=27):
        return [self.z() for _ in range(n)]

# ================================================================== parts
def part_hygiene():
    with open(__file__, encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    banned = {"flo" + "at", "comp" + "lex", "ma" + "th", "cma" + "th", "num" + "py", "sci" + "py", "sym" + "py",
              "ran" + "dom", "ev" + "al", "ex" + "ec"}
    imports, bad = set(), 0
    for nd in ast.walk(tree):
        if isinstance(nd, ast.Import):
            imports |= {a.name for a in nd.names}
        if isinstance(nd, ast.ImportFrom):
            imports.add(nd.module)
        bad += isinstance(nd, (ast.Assert, ast.Div))
        bad += isinstance(nd, ast.Constant) and type(nd.value).__name__ in banned
    toks = {t.string for t in tokenize.generate_tokens(io.StringIO(src).readline) if t.type == tokenize.NAME}
    CHECK("H.no_bare_asserts_no_true_division_no_nonexact_literals", bad == 0)
    CHECK("H.no_banned_names", not (toks & banned))
    CHECK("H.stdlib_imports_only", imports <= {"argparse", "ast", "io", "itertools", "json", "multiprocessing", "sys",
                                               "tokenize", "fractions"}, sorted(imports))
    reg = [(p, f.__name__) for p, f in PARTS]
    CHECK("H.registry_of_parts_matches_the_table", reg == [(p, "part_" + p) for p, _ in EXPECTED_CHECKS], "", len(reg))
    # the completeness gate itself: every single-item tampering of a perfect record must be rejected
    want = [e for _, cs in EXPECTED_CHECKS for e in cs]
    good = [(a, n, True) for a, n in want]
    bad = []
    for i, (a, n, _) in enumerate(good):
        bad.append(("missing " + a, good[:i] + good[i + 1:]))
        bad.append(("repeated " + a, good[:i + 1] + good[i:]))
        bad.append(("unexpected " + a, good[:i] + [(a + "x", n, True)] + good[i + 1:]))
        bad.append(("count of " + a, good[:i] + [(a, n - 1, True)] + good[i + 1:]))
        bad.append(("failed " + a, good[:i] + [(a, n, False)] + good[i + 1:]))
        if i:
            bad.append(("order ", good[:i - 1] + [good[i], good[i - 1]] + good[i + 1:]))
    CHECK("H.completeness_gate_rejects_every_single_tampering", manifest_problems(good, want) == []
          and all(any(p.startswith(w) for p in manifest_problems(b, want)) for w, b in bad) and len(bad) == 6 * len(want) - 1,
          "omit, repeat, rename, shorten, fail, swap: applied to each entry of the table and reported as such", len(want))


def oct_matrix(x):
    M = [[[x[i]] + [0] * 7 if i == j else None for j in range(3)] for i in range(3)]
    for (i, j), s in (((1, 2), 1), ((2, 0), 2), ((0, 1), 3)):
        M[i][j] = x[OFF[s]:OFF[s] + 8]
        M[j][i] = oconj(M[i][j])
    return M


def part_algebra():
    v = [Poly.var(i) for i in range(16)]
    x, y = v[:8], v[8:]
    CHECK("A.octonion_norm_multiplicative_symbolic", dot(omul(x, y), omul(x, y)) == dot(x, x) * dot(y, y))
    ok, n = True, 0
    for i in range(27):
        for j in range(27):
            p, q = oct_matrix(E(i)), oct_matrix(E(j))
            z = [[[0] * 8 for _ in range(3)] for _ in range(3)]
            for a in range(3):
                for b in range(3):
                    for k in range(3):
                        for s, t in ((p, q), (q, p)):
                            z[a][b] = [m + n_ for m, n_ in zip(z[a][b], omul(s[a][k], t[k][b]))]
            ok = ok and z == oct_matrix(P(E(i), E(j)))
            n += 1
    CHECK("A.Jordan_table_equals_octonion_matrix_anticommutator", ok, "all pairs of basis elements", n)
    PB = [[P(E(i), E(j)) for j in range(27)] for i in range(27)]
    ta = sum(1 for i in range(27) for j in range(27) for k in range(27)
             if PB[i][j][k] * METRIC[k] == PB[j][k][i] * METRIC[i])
    CHECK("A.trace_form_associative", ta == 27 * 27 * 27,
          "all 19683 index triples (i,j,k) evaluated and satisfying the identity", ta)
    rng, ok, n = LCG(1), True, 0
    for _ in range(3):                         # definition of Q8 without the adjoint shortcut
        a, b, c = rng.vec(), rng.vec(), rng.vec()
        w = U4(c, P(a, b))
        ok = ok and ip(c, add(U4(b, U4(a, w)), U4(a, U4(b, w)), -1)) == Q128(a, b, c) != 0
        ok = ok and Q128(b, a, c) == -Q128(a, b, c) == Q128(a, c, b)
        n += 1
    CHECK("A.Q8_definition_and_antisymmetry_on_dense_integer_triples", ok, "", n)


# ------------------------------------------------------------------ R: reduction to the slice and the sharp bound
SLICE_POS = (("A", (0, 1, 2, 3, 4, 11, 12, 19, 20)), ("B", tuple(range(27))), ("C", (0, 1, 2)))


def slice_vars():
    """C = diag(c), A in H3(C) (9 coordinates), B arbitrary (27 coordinates): 39 independent variables"""
    v = [Poly.var(i) for i in range(39)]
    return (v[3:6] + v[6:8] + [0] * 6 + v[8:10] + [0] * 6 + v[10:12] + [0] * 6), v[12:39], v[:3] + [0] * 24


def slice_domain(A, B, C):
    """number of coordinates that really are independent variables, or 0 if the domain is not the whole slice"""
    seen = []
    for name, X in (("A", A), ("B", B), ("C", C)):
        pos = dict(SLICE_POS)[name]
        if len(X) != 27:
            return 0
        for i, t in enumerate(X):
            mon = Poly.lift(t).t
            if i not in pos:
                if mon:
                    return 0
                continue
            if len(mon) != 1 or list(mon.values()) != [1]:
                return 0
            k = next(iter(mon))
            if k == 0 or (k & (k - 1)) != 0 or (k.bit_length() - 1) % BITS != 0:
                return 0
            seen.append(k)
    return len(set(seen)) if len(set(seen)) == len(seen) == 39 else 0


def color(X):
    """the 3x3 complex matrix M_X as (re, im); colour coordinates e2+i e3, e4+i e5, e6-i e7"""
    return [[(X[OFF[s] + 2], X[OFF[s] + 3]), (X[OFF[s] + 4], X[OFF[s] + 5]), (X[OFF[s] + 6], X[OFF[s] + 7] * -1)] for s in (1, 2, 3)]


def cmul(x, y):
    return x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0]


def cadd(x, y, c=1):
    return x[0] + y[0] * c, x[1] + y[1] * c


def cdet(M):
    r = (0, 0)
    for i in range(3):
        j, k = (i + 1) % 3, (i + 2) % 3
        r = cadd(r, cmul(M[0][i], cadd(cmul(M[1][j], M[2][k]), cmul(M[1][k], M[2][j]), -1)))
    return r


def vandermonde(c):
    return (c[0] - c[1]) * (c[0] - c[2]) * (c[1] - c[2])


def triple_im(A):
    """(Re, Im) of x1 x2 x3 for A in H3(C)"""
    return cmul(cmul((A[3], A[4]), (A[11], A[12])), (A[19], A[20]))


def lin_map(images, x):
    r = [0] * 27
    for i, t in enumerate(x):
        if not (t == 0):
            r = add(r, images[i], t)
    return r


def is_automorphism(images, scale=1):
    """phi(x) phi(y) = scale phi(xy) on all pairs of basis elements; returns the number of pairs, 0 on failure"""
    n = 0
    for i in range(27):
        for j in range(27):
            if not veq(P(images[i], images[j]), scal(scale, lin_map(images, P(E(i), E(j))))):
                return 0
            n += 1
    return n


def conj_by(R):
    """images of the basis under X -> R X R^T (R real)"""
    out = []
    for i in range(27):
        M = oct_matrix(E(i))
        Z = [[[sum((R[a][p] * R[b][q] * M[p][q][e] for p in range(3) for q in range(3)), Poly()) for e in range(8)]
              for b in range(3)] for a in range(3)]
        out.append([Z[0][0][0], Z[1][1][0], Z[2][2][0]] + Z[1][2] + Z[2][0] + Z[0][1])
    return out


def cyc_map(X):
    """conjugation by the cyclic permutation matrix: (d1,d2,d3|x1,x2,x3) -> (d2,d3,d1|x2,x3,x1)"""
    return [X[1], X[2], X[0]] + X[11:19] + X[19:27] + X[3:11]


def octonion_derivations():
    """D_ij(x) = [[e_i,e_j],x] - 3[e_i,e_j,x] as 8x8 integer matrices (columns = images)"""
    b = [[1 if k == i else 0 for k in range(8)] for i in range(8)]
    out = []
    for i in range(1, 8):
        for j in range(i + 1, 8):
            c = [s - t for s, t in zip(omul(b[i], b[j]), omul(b[j], b[i]))]
            D = []
            for x in b:
                asc = [s - t for s, t in zip(omul(omul(b[i], b[j]), x), omul(b[i], omul(b[j], x)))]
                D.append([s - t - 3 * u for s, t, u in zip(omul(c, x), omul(x, c), asc)])
            out.append(D)
    return out


def kernel_rows(rows, m):
    """rows = [head | rest], head of length m: the rest-parts of a basis of the combinations with head 0"""
    rows, out = [[F(v) for v in r] for r in rows], []
    for c in range(m):
        p = next((r for r in rows if r[c] != 0), None)
        if p is None:
            continue
        rows = [r for r in rows if r is not p]
        f = F(p[c].denominator, p[c].numerator)
        rows = [[a - r[c] * f * b for a, b in zip(r, p)] if r[c] != 0 else r for r in rows]
    for r in rows:
        if any(v != 0 for v in r):
            out.append(r[m:])
    return out


def rank_q(rows):
    return rank([[F(v) for v in r] for r in rows], lambda v: F(v.denominator, v.numerator))


def part_reduction():
    b = [[1 if k == i else 0 for k in range(8)] for i in range(8)]
    u = [Poly.var(i) for i in range(8)]
    N, uc, n, ok = dot(u, u), oconj(u), 0, True
    left, right = [omul(u, x) for x in b], [omul(x, u) for x in b]
    both = [omul(omul(uc, x), uc) for x in b]
    for i, j in itertools.product(range(8), repeat=2):
        z, w = omul(left[i], right[j]), omul(b[i], b[j])
        for k in range(8):
            ok = ok and omul(z, both[k])[0] == N * N * omul(w, b[k])[0]
            n += 1
    CHECK("R.slot_map_phi_u_preserves_the_cubic_form", ok,
          "Re((u x)(y u))(u* z u*) = |u|^4 Re(xy)z, symbolic in u, all basis x,y,z; so phi_u is an automorphism for |u| = 1", n)
    a, c = Poly.var(0), Poly.var(1)
    d = a * a - c * c
    R = [[d, a * c * -2, Poly()], [a * c * 2, d, Poly()], [Poly(), Poly(), a * a + c * c]]
    n = is_automorphism(conj_by(R), (a * a + c * c) * (a * a + c * c))
    CHECK("R.plane_rotation_is_an_automorphism", n == 729, "rotation by the angle 2 arg(a+ic), scaled, symbolic in a, c", n)
    n = is_automorphism([cyc_map(E(i)) for i in range(27)])
    m = [is_automorphism([scal(s, E(i)) for i, s in enumerate([1] * 3 + [e[1] * e[2]] * 8 + [e[2] * e[0]] * 8 + [e[0] * e[1]] * 8)])
         for e in itertools.product((1, -1), repeat=3)]
    CHECK("R.cyclic_permutation_and_sign_changes_are_automorphisms", n == 729 and m == [729] * 8, "", n + sum(m))
    # step 2b: slot 1 real stays put, slot 2 becomes |x2|
    ok, n = True, 0
    ws = [(b[k], b[j]) for k in range(8) for j in range(1, 8) if j != k]
    f35, f45 = F(3, 5), F(4, 5)
    ws += [([f35 * s + f45 * t for s, t in zip(b[k], b[j])], b[l]) for k in range(8) for j in range(8) for l in range(1, 8)
           if len({j, k, l}) == 3]
    for w, q in ws:
        p = [-t for t in omul(q, w)]
        x1 = omul(omul(oconj(p), omul(omul(oconj(q), b[0]), oconj(q))), oconj(p))
        ok = ok and p[0] == 0 and veq(x1, b[0]) and veq(omul(p, omul(q, w)), b[0])
        n += 1
    CHECK("R.step_2b_makes_slot_2_real_and_keeps_slot_1", ok, "unit w, imaginary unit b with <b,w> = 0, a = -bw", n)
    D = octonion_derivations()
    ok = all(veq(lin8(d, omul(b[i], b[j])), [s + t for s, t in zip(omul(d[i], b[j]), omul(b[i], d[j]))])
             for d in D for i in range(8) for j in range(8))
    flat = [d[1] + [t for col in d for t in col] for d in D]
    stab = kernel_rows(flat, 8)
    ok2 = True
    for s in stab:
        col = [s[8 * i:8 * i + 8] for i in range(8)]
        ok2 = ok2 and all(veq(lin8(col, omul(b[1], b[j])), omul(b[1], col[j])) for j in range(2, 8))
        ok2 = ok2 and col[2][3] + col[4][5] - col[6][7] == 0            # complex trace (the real part vanishes by skewness)
    r = (rank_q([f[8:] for f in flat]), rank_q([d[1] for d in D]), rank_q(stab))
    CHECK("R.Aut(O)_is_transitive_on_S6_with_SU(3)_stabiliser", ok and ok2 and r == (14, 6, 8),
          "derivations: dim %d, orbit of e1 has dim %d (open and compact in S^6), stabiliser of dim %d = su(3) on the colour space" % r, len(D))
    c3 = [Poly.var(0), Poly.var(1), -Poly.var(0) - Poly.var(1)]
    s2, dt = dot(c3, c3), c3[0] * c3[1] * c3[2]
    CHECK("R.discriminant_identity", 2 * vandermonde(c3) * vandermonde(c3) == s2 * s2 * s2 - 54 * dt * dt,
          "trace 0 and tr X^2 = 2 give Delta^2 = 4 - 27 det^2 <= 4")
    p, q, r = (Poly.var(i) for i in range(3))
    s = p + q + r
    CHECK("R.AM-GM_certificate", 2 * (s * s * s - 27 * p * q * r) == s * ((p - q) * (p - q) + (q - r) * (q - r) + (r - p) * (r - p))
          + 6 * (p * (q - r) * (q - r) + q * (r - p) * (r - p) + r * (p - q) * (p - q)))
    v = [Poly.var(i) for i in range(18)]
    M = [[(v[6 * i + 2 * j], v[6 * i + 2 * j + 1]) for j in range(3)] for i in range(3)]

    def cc(z):
        return z[0], -z[1]

    def n2(z):
        return z[0] * z[0] + z[1] * z[1]
    w = [cadd(cmul(M[1][(k + 1) % 3], M[2][(k + 2) % 3]), cmul(M[1][(k + 2) % 3], M[2][(k + 1) % 3]), -1) for k in range(3)]
    h = (0, 0)
    for k in range(3):
        h = cadd(h, cmul(M[1][k], cc(M[2][k])))
    nr = [sum((n2(z) for z in row), Poly()) for row in M]
    rem = sum((n2(cadd(cmul(M[0][j], cc(w[k])), cmul(M[0][k], cc(w[j])), -1)) for j in range(3) for k in range(j + 1, 3)), Poly())
    CHECK("R.Hadamard_inequality_with_remainder", nr[0] * nr[1] * nr[2] - n2(cdet(M)) == nr[0] * n2(h) + rem,
          "|det M|^2 <= |z1|^2 |z2|^2 |z3|^2, symbolic in 18 variables")


def lin8(cols, x):
    return [sum(cols[j][i] * x[j] for j in range(8)) for i in range(8)]


# ------------------------------------------------------------------ M: MUB frames
def witness_K():
    """canonical maximal triple on the slice, spin-1, in Q(sqrt3)"""
    r = K(0, F(1, 3))                          # 1/sqrt3
    A, B = [0] * 27, [0] * 27
    A[3], A[11], A[20] = r, r, r               # (1, 1, e1)/sqrt3
    B[5], B[15], B[26] = -r, -r, -r            # -(e2, e4, e7)/sqrt3
    return A, B, [1, 0, -1] + [0] * 24


def spin1_frame(X):
    S2 = scal(F(1, 2), P(X, X))
    return [scal(F(1, 2), add(S2, X)), add(ID, S2, -1), scal(F(1, 2), add(S2, X, -1))]


def vbar(u):
    return [K.lift(t).bar() for t in u]


DEG = list(itertools.product(range(3), repeat=3))
BASE = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def dadd(g, h):
    return tuple((a + b) % 3 for a, b in zip(g, h))


def dneg(g):
    return tuple(-a % 3 for a in g)


def dependent(g, h):
    return not any(g) or not any(h) or h == g or h == dneg(g)


def grading():
    """u_g, g in Z3^3 (exponents of A,B,C).  Phase convention: u_{-g} = conj u_g on the axes, then
    u_{(a,b,0)} = -2 u_{(a,0,0)} o u_{(0,b,0)} and u_{(a,b,c)} = -2 u_{(a,b,0)} o u_{(0,0,c)}, in this order"""
    u = {(0, 0, 0): ID}
    for g, X in zip(BASE, witness_K()):
        q = spin1_frame(X)
        u[g] = add(add(q[0], scal(OM, q[1])), scal(OM * OM, q[2]))
    for g in BASE:
        u[dneg(g)] = vbar(u[g])
    for a, b in itertools.product(range(3), repeat=2):
        if a and b:
            u[(a, b, 0)] = scal(-1, P(u[(a, 0, 0)], u[(0, b, 0)]))
    for a, b, c in itertools.product(range(3), repeat=3):
        if c and (a or b):
            u[(a, b, c)] = scal(-1, P(u[(a, b, 0)], u[(0, 0, c)]))
    return u


def phase(g, h):
    """exponent k with u_g o u_h = w^k u_{g+h} (dependent degrees) or -(1/2) w^k u_{g+h} (independent degrees)"""
    return (g[0] * h[1] - g[1] * h[0]) * (h[2] - g[2]) % 3


POINTS = [g for g in itertools.product(range(3), repeat=3) if any(g) and next(a for a in g if a) == 1]
PG23 = ((0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 2), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2),
        (1, 2, 0), (1, 2, 1), (1, 2, 2))
MIXED = ((1, 1, 1), (1, 1, 2), (1, 2, 1), (1, 2, 2))
SIDES = ((0, 1, 1), (0, 1, 2), (1, 0, 1), (1, 0, 2), (1, 1, 0), (1, 2, 0))


def frame_of(u):
    out = []
    for j in range(3):
        w = [K(1), OM, OM * OM][j]
        x = scal(w.bar(), u)
        out.append(scal(F(1, 3), add(ID, add(x, vbar(x)))))
    return out


def frame_owner(fr, x):
    """the point whose frame contains the idempotent x (the 13 frames are pairwise unbiased, so ownership is unique)"""
    return next(g for g in fr if any(veq(x, p) for p in fr[g]))


def frames_eq_up_to_permutation(f1, f2):
    """do two frames agree as sets of idempotents, up to ordering?"""
    return any(all(veq(a, b) for a, b in zip(f1, [f2[i] for i in p])) for p in itertools.permutations(range(3)))


def spin_of(u):
    """6 (q_0 - q_2): integral over Z[sqrt3]"""
    f = frame_of(u)
    r = []
    for t in add(f[0], f[2], -1):
        c = [F(6 * a) for a in K.lift(t).c]
        if any(a.denominator != 1 for a in c):
            CHECK("M.integrality", False)
        r.append(K(*[int(a) for a in c]) if any(c) else 0)
    return r


SCALE_PHI = 128 * 6 ** 9                       # Q128 on three 6x-scaled spin-1 elements


def q8_sixth(X, Y, Z):
    """27 Q8 / 4 = 54 Phi_8 for three 6x-scaled spin-1 frame elements"""
    q = K.lift(Q128(X, Y, Z))
    return [F(27 * a, 4 * SCALE_PHI) for a in q.c]


def part_mub_frames():
    u = grading()
    CHECK("M.27_homogeneous_elements_u_g^2=u_-g_and_u_-g=conj(u_g)",
          len(u) == 27 and all(veq(P(u[g], u[g]), scal(2, u[dneg(g)])) and veq(vbar(u[g]), u[dneg(g)]) for g in u),
          "over Q(sqrt3,i)", len(u))
    ok, W, cnt, dp = True, [K(1), OM, OM * OM], [0, 0, 0], 0
    for g in DEG:
        for h in DEG:
            k = phase(g, h)
            c = W[k] if dependent(g, h) else W[k] * F(-1, 2)
            ok = ok and veq(P(u[g], u[h]), scal(2 * c, u[dadd(g, h)]))
            if dependent(g, h):
                dp += 1
                ok = ok and k == 0
            else:
                cnt[k] += 1
    CHECK("M.Z3^3_grading_with_explicit_phases", ok and cnt == [336, 144, 144] and dp == 105,
          "-2 u_g o u_h = w^k u_{g+h}, k = (g1 h2 - g2 h1)(h3 - g3), for independent g, h (phases 1, w, w^2: %d, %d, %d); "
          "u_g o u_h = u_{g+h} for dependent ones" % tuple(cnt), sum(cnt) + dp)
    r = [ip(u[g], vbar(u[h])) == (3 if g == h else 0) for g in DEG for h in DEG]
    CHECK("M.homogeneous_elements_orthogonal_norm_3", all(r), "hence a basis", len(r))
    fr = {g: frame_of(u[g]) for g in POINTS}
    CHECK("M.13_points_of_PG(2,3)", tuple(POINTS) == PG23 and tuple(fr) == PG23, "literal list", len(POINTS))
    ok, n = True, 0
    for f in fr.values():
        ok = ok and veq(add(add(f[0], f[1]), f[2]), ID)
        for i in range(3):
            ok = ok and tr(f[i]) == 1 and veq(P(f[i], f[i]), scal(2, f[i])) and all(K.lift(t).c[2:] == (0, 0) for t in f[i])
            ok = ok and veq(P(f[i], f[(i + 1) % 3]), [0] * 27)
            n += 1
    CHECK("M.13_exact_Jordan_frames_over_Q(sqrt3)", ok, "real primitive orthogonal idempotents", n)
    r, pairs = [], set()
    for g, h in itertools.combinations(POINTS, 2):
        for p in fr[g]:
            for q in fr[h]:
                pairs.add((frame_owner(fr, p), frame_owner(fr, q)))   # the pair actually evaluated
                r.append(ip(p, q) == F(1, 3))
    CHECK("M.13_frames_PAIRWISE_MUTUALLY_UNBIASED", all(r) and len(pairs) == 78 and len(r) == 702,
          "all 78 distinct frame pairs x 9 overlaps equal 1/3", len(r))
    W = [add(f[i], f[2], -1) for f in fr.values() for i in (0, 1)]
    CHECK("M.traceless_planes_fill_J3(O)_0", rank_k(W) == 26 and all(tr(w) == 0 for w in W),
          "13 x 2 = 26 = dim J3(O)_0: with orthogonality of MUB planes, M_max <= 13, so M_max = 13", len(W))
    can = [spin1_frame(X) for X in witness_K()]
    ok = all(all(veq(p, q) for p, q in zip(f, fr[g])) for g, f in zip(BASE, can))
    CHECK("M.canonical_maximal_triple_is_three_of_the_13", ok and len(can) == 3, "", len(can))
    ph = q8_sixth(*[spin_of(u[g]) for g in BASE])
    CHECK("M.canonical_triple_has_Phi8=1/54", ph == [1, 0, 0, 0], "54 Phi8 = %s" % ph[0])
    # H2(O): the spin factor inside the Peirce-1 space of E1+E2
    e12 = [1, 1, 0] + [0] * 24
    sig = [[1, -1, 0] + [0] * 24] + [E(OFF[3] + k) for k in range(8)]
    fr2 = [[scal(F(1, 2), add(e12, s, c)) for c in (1, -1)] for s in sig]
    ok = all(veq(P(p, p), scal(2, p)) and tr(p) == 1 for f in fr2 for p in f) and all(veq(P(f[0], f[1]), [0] * 27) for f in fr2)
    ok = ok and all(ip(p, q) == F(1, 2) for f, g in itertools.combinations(fr2, 2) for p in f for q in g)
    CHECK("M.H2(O)_has_9_MUB_frames", ok, "9 = dim H2(O)_0 orthogonal lines, so 9 is the maximum", len(fr2))


# ------------------------------------------------------------------ T: triples
def part_triples():
    index = [t for n, t in enumerate(itertools.combinations(POINTS, 3))]
    want = [(PG23[i], PG23[j], PG23[k]) for i in range(13) for j in range(i + 1, 13) for k in range(j + 1, 13)]
    CHECK("T.index_set_is_all_286_triples", index == want, "compared with an independent enumeration of a literal point list", len(index))
    u = grading()
    X = {g: spin_of(u[g]) for g in POINTS}
    seen, ok, cnt = [], True, {-1: 0, 0: 0, 1: 0}
    for t in index:
        d = (det3(t) + 1) % 3 - 1
        ev = [X[g] for g in t]                    # the exact operands about to be evaluated
        if q8_sixth(*ev) == [d, 0, 0, 0]:
            cnt[d] += 1
            seen.append(tuple(next(h for h in POINTS if veq(X[h], x)) for x in ev))   # the triple actually evaluated
        else:
            ok = False
    CHECK("T.54_Phi8(g,h,k)=det(g,h,k)_mod_3",
          ok and seen == want and len(set(seen)) == 286 and (cnt[0], cnt[1], cnt[-1]) == (52, 108, 126),
          "collinear (value 0): %d; value +1: %d; value -1: %d; all 286 distinct triples evaluated"
          % (cnt[0], cnt[1], cnt[-1]), len(seen))
    gen = [g for g in POINTS if all(det3(t) % 3 for t in itertools.combinations(BASE + (g,), 3))]
    CHECK("T.exactly_4_points_give_four_maximal_triples", tuple(gen) == MIXED, "D = [1:+-1:+-1]", len(gen))
    prs = list(itertools.combinations(MIXED, 2))
    ok = all(any(det3((e, g, h)) % 3 == 0 for e in BASE) for g, h in prs)
    CHECK("T.no_two_of_them_can_coexist_without_a_vanishing_triple", ok, "so no 5 frames with all 10 triples maximal", len(prs))
    arcs = [sum(all(det3(t) % 3 for t in itertools.combinations(s, 3)) for s in itertools.combinations(POINTS, m)) for m in (4, 5)]
    CHECK("T.PG(2,3)_has_234_four-arcs_and_no_five-arc", arcs == [234, 0])
    signs = list(itertools.product((1, 2), repeat=3))
    r = [(dadd(h, k) == dneg(g)) == (h == g and k == g) for g in signs for h in signs for k in signs]
    CHECK("T.rigidity_combinatorics_h+k=-g_iff_h=k=g", all(r),
          "so u^2 = conj u on the 8 mixed degrees gives z_g^2 = conj z_g; with sum |z_g|^2 = 1 one z_g survives", len(r))
    ok, n = True, 0
    for g in DEG:                              # which half of J3(O) = H3(C) + M3(C) carries u_g
        inner = [t for i, t in enumerate(u[g]) if i < 3 or (i - 3) % 8 < 2]
        outer = [t for i, t in enumerate(u[g]) if i >= 3 and (i - 3) % 8 >= 2]
        ok = ok and all(t == 0 for t in (outer if g[1] == 0 else inner))
        n += 1
    CHECK("T.colour_part_M3(C)=span_of_degrees_with_nonzero_B-exponent", ok, "the 9 degrees with B-exponent 0 span H3(C)", n)


# ------------------------------------------------------------------ S: stabilisers;  V: moduli
def extend(im):
    """im = [(degree, phase)] for the images of u_100, u_010, u_001; the only possible multiplicative real extension"""
    def mul(x, y):
        return dadd(x[0], y[0]), (x[1] + y[1] + phase(x[0], y[0])) % 3
    M = {(0, 0, 0): ((0, 0, 0), 0)}
    for e, (d, k) in zip(BASE, im):
        M[e], M[dneg(e)] = (d, k), (dneg(d), -k % 3)
    for a, b in itertools.product((1, 2), repeat=2):
        M[(a, b, 0)] = mul(M[(a, 0, 0)], M[(0, b, 0)])
    for a, b, c in DEG:
        if c and (a or b):
            M[(a, b, c)] = mul(M[(a, b, 0)], M[(0, 0, c)])
    return M


def multiplicative(M):
    """does u_g -> w^k u_h, (h, k) = M[g], respect all 729 products and complex conjugation?"""
    if len({v[0] for v in M.values()}) != 27:
        return False
    for g in DEG:
        if M[dneg(g)] != (dneg(M[g][0]), -M[g][1] % 3):
            return False
        for h in DEG:
            s = M[dadd(g, h)]
            if dadd(M[g][0], M[h][0]) != s[0] or dependent(g, h) != dependent(M[g][0], M[h][0]) \
                    or (M[g][1] + M[h][1] + phase(M[g][0], M[h][0]) - phase(g, h) - s[1]) % 3:
                return False
    return True


def fixes_frame(M, g):
    return M[g][0] in (g, dneg(g))


def orbit_directions():
    ds = []
    for i, s in ((0, 3), (1, 1), (2, 2)):
        for e in range(8):
            ds.append((E(i), E(OFF[s] + e)))
    return ds + [(E(3 + i), E(3 + j)) for i in range(8) for j in range(i)]


def reim(v):
    return [p for t in v for p in (K(*K.lift(t).c[:2]), K(*K.lift(t).c[2:]))]


def tangent_data(u, d, ds):
    """f4-orbit directions of the grading element d and their unbiasedness derivatives, in real coordinates;
    the first result is the degree of d recovered from u, so callers record what was actually evaluated"""
    g = next(h for h in DEG if veq(u[h], d))
    T = [add(P(x, P(y, d)), P(y, P(x, d)), -1) for x, y in ds]
    return g, [reim(v) for v in T], [reim([z for b in BASE for z in (ip(v, u[b]), ip(v, vbar(u[b])))]) for v in T]


def part_stabilisers():
    u = grading()
    A, B, C = witness_K()
    span, todo = [ID, A, B, C], True
    while todo:                                # closure of span(I,A,B,C) under the product
        r, todo = rank_k(span), False
        for x, y in itertools.combinations_with_replacement(span[:], 2):
            z = P(x, y)
            if rank_k(span + [z]) > r:
                span, r, todo = span + [z], r + 1, True
            if r == 27:
                todo = False
                break
    CHECK("S.canonical_triple_generates_J3(O)", rank_k(span) == 27,
          "an automorphism fixing all 9 labelled idempotents fixes A, B, C, hence everything: stabiliser of order 1", rank_k(span))
    chars = [extend([(e, k) for e, k in zip(BASE, ks)]) for ks in itertools.product(range(3), repeat=3)]
    ok = all(multiplicative(M) and all(M[g] == (g, sum(a * M[e][1] for a, e in zip(g, BASE)) % 3) for g in DEG) for M in chars)
    ok = ok and all(fixes_frame(M, g) for M in chars for g in PG23)
    ok = ok and sum(all(M[g][1] == 0 for g in PG23) for M in chars) == 1
    CHECK("S.27_characters_are_automorphisms_fixing_every_frame_setwise", ok,
          "u_g -> chi(g) u_g; each cyclically permutes the idempotents inside the 13 frames", len(chars))
    trial, good, phase_tuples = 0, {}, set()
    for p in itertools.permutations(range(3)):
        for sg in itertools.product((1, 2), repeat=3):
            for ks in itertools.product(range(3), repeat=3):
                phase_tuples.add(ks)          # the exact phase tuple about to be evaluated
                M = extend([(tuple(s * a % 3 for a in BASE[i]), k) for i, s, k in zip(p, sg, ks)])
                trial += 1
                if multiplicative(M):
                    good.setdefault(p, []).append((sg, M))
    same = good.get((0, 1, 2), [])
    ok = len(same) == 108 and all(sg.count(2) % 2 == 0 for sg, _ in same) and sum(sg == (1, 1, 1) for sg, _ in same) == 27 \
        and len(phase_tuples) == 27
    CHECK("S.labelled_frames_unlabelled_idempotents_order_108", ok,
          "of the 6^3 = 216 permutations of idempotents inside A, B, C exactly the 108 with product of signs +1 extend; "
          "all 27 distinct phase tuples evaluated", len(same))
    n = sum(len(v) for v in good.values())
    CHECK("S.unordered_triple_of_frames_order_648", trial == 1296 and n == 648 and all(len(v) == 108 for v in good.values()) and len(good) == 6,
          "648 of the 1296 = 6 * 216 candidates extend", n)
    cyc = extend([((0, 1, 0), 0), ((0, 0, 1), 0), ((1, 0, 0), 0)])
    CHECK("S.cyclic_automorphism_(A,B,C)->(B,C,A)_exists", multiplicative(cyc), "checked on all products, phases included", 729)
    ok, reach = True, set()
    for D in MIXED:
        ok = ok and sum(fixes_frame(M, D) for _, M in same) == 27
    for sg, M in same:
        d = M[(1, 1, 1)][0]
        reach.add(d if d[0] == 1 else dneg(d))
    CHECK("S.the_four_extensions_form_one_orbit_with_isotropy_27", ok and tuple(sorted(reach)) == MIXED,
          "orbit of [1:1:1] under the group of order 108; isotropy = the 27 characters", len(reach))
    # tangent representation of the 27 characters at the solution [1:1:1]
    D = (1, 1, 1)
    hD, T, L = tangent_data(u, u[D], orbit_directions())
    ker, piv = [], {}
    for l, t in zip(L, T):                     # exact elimination of the 12 linear conditions
        row = [K.lift(x) for x in l + t]
        for c, p in sorted(piv.items()):
            if not (row[c] == 0):
                f = row[c]
                row = [x - f * y for x, y in zip(row, p)]
        c = next((c for c in range(12) if not (row[c] == 0)), None)
        if c is None:
            ker.append(row[12:])
        else:
            f = row[c].inv()
            piv[c] = [f * x for x in row]
    comp = {g: [] for g in DEG}
    for v in ker:
        z = [v[2 * i] + K(0, 0, 1) * v[2 * i + 1] for i in range(27)]
        for g in DEG:
            comp[g].append(reim([ip(z, vbar(u[g]))]))
    e = BASE
    wts = {w for i in range(3) for w in (e[i], dneg(e[i]))}
    wts |= {w for i in range(3) for j in range(i) for w in (dadd(e[i], dneg(e[j])), dadd(e[j], dneg(e[i])))}
    supp = {dadd(g, dneg(D)) for g in DEG if any(not (x == 0) for r in comp[g] for x in r)}
    codim = []
    for ks in itertools.product(range(3), repeat=3):
        if any(ks):
            moved = [g for g in DEG if dot(ks, dadd(g, dneg(D))) % 3]
            r = rank_k([[x for g in moved for x in comp[g][i]] for i in range(len(ker))])
            codim.append(r)
            if r != sum(dot(ks, w) % 3 != 0 for w in wts):
                codim.append(-1)
    freq = tuple((c, codim.count(c)) for c in sorted(set(codim)))
    CHECK("S.tangent_characters_at_[1:1:1]", hD == D and rank_k(ker) == 12 and supp == wts and len(wts) == 12
          and freq == ((6, 8), (8, 6), (10, 12)),
          "weights {+-e_i, +-(e_i-e_j)}; (fixed-space codimension, number of characters) = %s: no nontrivial one acts trivially" % (freq,), len(codim))


def part_moduli():
    u = grading()
    ds = orbit_directions()
    CHECK("V.orbit_directions_span_f4", rank_k([[t for k in range(27) for t in add(P(x, P(y, E(k))), P(y, P(x, E(k))), -1)]
                                                for x, y in ds]) == 52, "", len(ds))
    pts = [(1, 1, 1), (1, 1, 2), (1, 2, 1), (1, 2, 2), (0, 1, 1), (0, 1, 2), (1, 0, 1), (1, 0, 2), (1, 1, 0), (1, 2, 0)]
    seen, res, evaluated = [], {}, set()
    CHECK("V.all_grading_frames_outside_the_base_are_visited", tuple(pts) == MIXED + SIDES and set(pts) == set(PG23) - set(BASE),
          "4 mixed points and 6 side points", len(pts))
    for g in pts:
        h, T, L = tangent_data(u, u[g], ds)     # h = degree of the operand actually evaluated
        res[h] = (rank_k(T), rank_k(L))
        seen.append(h)
        evaluated.add(h)
    ok = tuple(seen) == MIXED + SIDES and evaluated == set(pts)
    CHECK("V.solution_space_smooth_of_dimension_12_at_[1:+-1:+-1]", ok and all(res.get(g) == (24, 12) for g in MIXED),
          "frame orbit of dimension 24, 12 independent equations; all 10 distinct grading frames evaluated",
          sum(g in res for g in MIXED))
    CHECK("V.rank_drops_to_10_at_the_six_side_points", ok and all(res.get(g) == (24, 10) for g in SIDES),
          "tangent space of dimension 14; smoothness not claimed", sum(g in res for g in SIDES))
    # explicit 4th frame which is not a grading frame
    h = F(1, 2)
    U = [0] * 27
    U[7], U[8] = K(h), K(0, 0, h)              # (e4 + i e5)/2
    U[17], U[18] = K(h), K(0, 0, -h)           # (e6 - i e7)/2
    Z = P(U, U)
    U = add(U, [0] * 19 + [K.lift(t).bar() * h for t in Z[19:]])
    ok = veq(P(U, U), scal(2, vbar(U))) and veq(P(U, vbar(U)), scal(2, ID))
    f = frame_of(U)
    ok = ok and all(ip(p, q) == F(1, 3) for b in BASE for p in frame_of(u[b]) for q in f)
    # the witness is genuinely NOT a grading frame: it is not +-u_g (or its conjugate) for any degree g, its
    # frame (and the reversed frame) is not a grading frame up to permutation, and it has nonzero components
    # on the three distinct grading lines (2,2,0), (2,2,1), (2,2,2) -- so u[(2,2,0)] and every other grading
    # element are explicitly rejected as substitutes
    lines = sorted(g for g in DEG if not (ip(U, vbar(u[g])) == 0))
    not_grading = not any(veq(U, scal(s, u[g])) or veq(vbar(U), scal(s, u[g])) for g in DEG for s in (1, -1)) \
        and not any(frames_eq_up_to_permutation(f, frame_of(u[g]))
                    or frames_eq_up_to_permutation(frame_of(vbar(U)), frame_of(u[g])) for g in PG23) \
        and lines == [(2, 2, 0), (2, 2, 1), (2, 2, 2)]
    ph = []
    for V_ in (U, vbar(U)):
        X = [spin_of(u[b]) for b in BASE] + [spin_of(V_)]
        ph.append([q8_sixth(*[X[i] for i in t]) for t in ((0, 1, 3), (0, 2, 3), (1, 2, 3))])
    val = [[p[0] if p[1:] == [0, 0, 0] else None for p in r] for r in ph]
    CHECK("V.explicit_non_grading_4th_frame_signed_values_(0,1,-1)", ok and not_grading and val[0] == [0, 1, -1],
          "54 Phi8(ABD, ACD, BCD) = %s; witness excluded from all 13 grading frames (up to sign and permutation), "
          "nonzero grading components exactly on (2,2,0), (2,2,1), (2,2,2)" % ", ".join(str(x) for x in val[0]), len(val[0]))
    CHECK("V.reversing_that_frame_negates_the_values", val[1] == [0, -1, 1],
          "conjugate frame: %s" % ", ".join(str(x) for x in val[1]), len(val[1]))


# ------------------------------------------------------------------ G: Glennie's identities
def part_special():
    w = [Word({c: 1}) for c in "xyz"]
    g8, g9 = G8x128(*w), G9x128(*w)
    CHECK("G.G8_and_G9_vanish_in_the_free_associative_algebra", not g8.t and not g9.t,
          "so they vanish identically on EVERY special Jordan algebra, incl. H_n(R), H_n(C), H_n(H)")
    CHECK("G.H8_and_H9_are_the_expected_associative_words", H8x128(*w).t == {"xyzyxzxy": 64, "yxzxyzyx": 64}
          and H9x128(*w).t == {"xzxxzyyzy": 128, "yzyyzxxzx": 128}, "H8 = xyzyxzxy + reversal, H9 = xzxxzyyzy + reversal: nonzero, "
          "symmetric in x <-> y")
    rng, ok, names = LCG(9), True, []
    for name, n, m in (("H3(R)", 3, 1), ("H3(C)", 3, 2), ("H3(H)", 3, 4), ("H4(H)", 4, 4)):
        def herm():
            M = [[None] * n for _ in range(n)]
            for i in range(n):
                M[i][i] = [rng.z(), 0, 0, 0]
                for j in range(i):
                    q = [rng.z() if k < m else 0 for k in range(4)]
                    M[i][j], M[j][i] = q, [q[0], -q[1], -q[2], -q[3]]
            return HM(M)
        for _ in range(2):
            X, Y, Z = herm(), herm(), herm()
            ok = ok and G9x128(X, Y, Z).zero() and G8x128(X, Y, Z).zero() and not H9x128(X, Y, Z).zero()
            names.append(name)
    CHECK("G.G8=G9=0_but_H9!=0_on_special_integer_instances", ok, ", ".join(names), len(names))
    A, B, C = witness_K()
    A, B = [t * 3 for t in A], [t * 3 for t in B]           # sqrt3 A, sqrt3 B
    CHECK("G.G9_nonzero_on_J3(O)", not veq(G9x128(A, B, C), [0] * 27))


def part_g9_pairings():
    A, B, C = slice_vars()
    n = slice_domain(A, B, C)
    CHECK("G.pairings_domain_is_the_whole_39-variable_slice", n == 39, "", n)
    q = Q128(A, B, C)
    g9 = G9x128(A, B, C)
    dom = slice_domain(A, B, C)        # re-validate the exact operands evaluated above, after construction
    CHECK("R.Q8=2_Delta(C)_Im(a1a2a3)_Im_det_M_B_on_the_slice", dom == 39 and q == 256 * vandermonde(C) * triple_im(A)[1] * cdet(color(B))[1]
          and len(q.t) == 576, "39-variable polynomial identity; no diagonal entry of A or B and no H3(C)-part of B occurs", len(q.t))
    CHECK("R.Q8_is_alternating_in_all_three_arguments", dom == 39 and Q128(A, C, B) == -q and Q128(B, A, C) == -q,
          "symbolic on the slice", 2)
    dirs = (0, 1, 2, 3, 4, 5, 12, 13, 14)       # 3 shift directions + 6 diagonal directions of A and B
    ev = [q.diff(i) for i in dirs]              # the exact derivative directions about to be evaluated
    CHECK("R.Q8_is_invariant_under_scalar_shifts", dom == 39 and ev[0] + ev[1] + ev[2] == 0 and all(t == 0 for t in ev[3:])
          and len(ev) == 9 and len(set(dirs)) == 9,
          "d/dt of C + tI vanishes and the diagonals of A, B do not occur; all 9 distinct directions evaluated", len(ev))
    CHECK("G.<G9,I>=6_Q8", dom == 39 and tr(g9) == q * 6, "39-variable identity on the slice, hence on J3(O)^3")
    CHECK("G.<G9,A>=4_tr(A)_Q8", dom == 39 and ip(g9, A) == tr(A) * q * 4)
    CHECK("G.<G9,B>=4_tr(B)_Q8", dom == 39 and ip(g9, B) == tr(B) * q * 4)
    CHECK("G.<G9,C>=0", dom == 39 and ip(g9, C) == 0, "so on traceless triples only <G9,I> survives")


def part_g9_structure():
    A, B, C = slice_vars()
    n = slice_domain(A, B, C)
    CHECK("G.gradient_domain_is_the_whole_39-variable_slice", n == 39, "", n)
    q = Q128(A, B, C)
    gc = G8x128(A, B, C)
    gseq = grad128(A, B, C)
    dom = slice_domain(A, B, C)        # re-validate the exact operands evaluated above, after construction
    CHECK("G.<G8x128,C>=3_Q128_standard_<G8_std,C>=3_Q8_and_<G8x128,A>=<G8x128,B>=<G8x128,I>=0",
          dom == 39 and ip(gc, C) == q * 3 and ip(gc, A) == 0 and ip(gc, B) == 0
          and tr(gc) == 0,
          "raw vector G8x128 = 128*G8_std: <G8x128,C> = 3*Q128, i.e. standard <G8_std,C> = 3*Q8 after /128 "
          "(McCrimmon doubled scale <G8_McCrimmon,C> = 6*Q8 after /64)")
    r, comp = [], set()
    for i in range(27):
        s, t = gseq[i], gc[i]          # the exact component pair about to be compared
        comp.add((tuple(sorted(s.t.items())), tuple(sorted(t.t.items()))))
        r.append(s == t)
    CHECK("G.G8x128=grad128_standard_G8_std=grad_C_Q8", dom == 39 and all(r) and len(comp) == 27 and len(r) == 27,
          "raw vector: G8x128 = grad128, i.e. standard G8_std = grad_C Q8 after /128 "
          "(McCrimmon doubled scale G8_McCrimmon = 2*grad_C Q8 after /64); all 27 distinct component pairs on the slice", len(r))


def part_g9_from_g8():
    A, B, C = slice_vars()
    n = slice_domain(A, B, C)
    CHECK("G.structure_domain_is_the_whole_39-variable_slice", n == 39, "", n)
    rhs = add(add(P(A, G8x128(B, C, A)), P(B, G8x128(C, A, B))), P(C, G8x128(A, B, C)), -1)
    r = [s == t for s, t in zip(G9x128(A, B, C), rhs)]
    dom = slice_domain(A, B, C)        # re-validate the exact operands evaluated above, after construction
    CHECK("G.G9=A.G8(B,C,A)+B.G8(C,A,B)-C.G8(A,B,C)", dom == 39 and all(r) and len(r) == 27,
          "= 2 (A o grad_A + B o grad_B - C o grad_C) Q8, all components on the slice", len(r))


def dense_triples(rng, m, frac=False):
    """dense off-slice triples with three nonzero traces"""
    out = []
    while len(out) < m:
        t = [rng.vec() for _ in range(3)]
        if frac:
            t = [[F(v, 1 + (i + j) % 3) for i, v in enumerate(x)] for j, x in enumerate(t)]
        if all(tr(x) != 0 for x in t):
            out.append(t)
    return out


def part_g9_generic():
    rng = LCG(5)
    a, b, c = dense_triples(rng, 1)[0]
    g, r, dirs = grad128(a, b, c), [], set()
    for k in range(27):                        # cubic coefficient extraction in the direction E_k
        h = E(k)                               # the exact direction about to be evaluated
        dirs.add(tuple(h))
        r.append(Q128(a, b, add(c, h)) - Q128(a, b, add(c, h, -1)) - 2 * Q128(a, b, h) == 2 * ip(g, h))
    CHECK("G.gradient_formula_oracle_in_every_coordinate", all(r) and len(dirs) == 27 and len(r) == 27,
          "p(C+H) - p(C-H) - 2p(H) = 2<grad p(C),H> off the slice, all 27 distinct directions E(k) evaluated", len(r))
    ok, n = True, 0
    for a, b, c in dense_triples(rng, 3) + dense_triples(rng, 2, True):
        g9, q = G9x128(a, b, c), Q128(a, b, c)
        rhs = add(add(P(a, G8x128(b, c, a)), P(b, G8x128(c, a, b))), P(c, G8x128(a, b, c)), -1)
        ok = ok and q != 0 and veq(g9, rhs) and veq(G8x128(a, b, c), grad128(a, b, c))
        ok = ok and [tr(g9), ip(g9, a), ip(g9, b), ip(g9, c)] == [6 * q, 4 * tr(a) * q, 4 * tr(b) * q, 0]
        n += 1
    CHECK("G.identities_and_all_four_pairings_on_dense_off-slice_triples", ok, "integer and rational, nonzero traces; "
          "independent of the reduction to the slice", n)
    A, B, C = witness_K()
    q = K.lift(Q128(A, B, C)) * F(1, 128)
    g8, g9 = scal(F(1, 64), G8x128(A, B, C)), scal(F(1, 128), G9x128(A, B, C))
    CHECK("G.sup<G9,I>=8/9_attained_at_the_Q8_maximiser", q == F(4, 27) and K.lift(tr(g9)) == F(8, 9))
    CHECK("G.|G8|^2=32/81_at_the_Q8_maximiser", K.lift(ip(g8, g8)) == F(32, 81),
          "McCrimmon doubled scale (g8 = G8x128/64 = 2*G8_std): |G8_McCrimmon|^2 = 32/81, which is 4x the "
          "standard |G8_std|^2 = 8/81 (g8_std = G8x128/128, verified in part norm_scale); equals the polarisation bound 4 (3 (4/27) 2 2^(-3/2))^2")
    grad2 = 9 * F(4, 27) * F(4, 27) * 4 * F(1, 8)        # |grad Q8|^2 <= (3 M |C|^2)^2, M = (4/27) 2^(-3/2), |C|^2 = 2
    CHECK("G.polarisation_bound_arithmetic", 4 * grad2 == F(32, 81) and 36 * grad2 == F(32, 9),
          "grad2 = |grad_C Q8|^2 <= (3 M |C|^2)^2 = 8/81 is the STANDARD bound; McCrimmon doubled scale |G8_McCrimmon|^2 <= 4|grad|^2 = 32/81 (sharp); |G9|^2 <= (2*3*|grad|)^2 = 32/9 (crude)")
    CHECK("G.|G9|^2=160/243_at_the_Q8_maximiser", K.lift(ip(g9, g9)) == F(160, 243))
    sq = [P(X, X) for X in (A, B, C)]
    CHECK("G.G9=(4/9)(A^2+B^2-C^2)_at_the_Q8_maximiser",
          veq(g9, scal(F(2, 9), add(add(sq[0], sq[1]), sq[2], -1))))


# ------------------------------------------------------------------ N: the norm of G9
# reduced family: C = diag(1,0,-1), A = (0 | s1, s2, s3 e1), M_B = diag(1,1,i) R, R real 3x3
Y0 = S(F(123, 192), F(-1, 192))                 # |x_2|^2 = (123 - sqrt2329)/192


def family(s, R):
    A, B = [0] * 27, [0] * 27
    A[3], A[11], A[20] = s
    for n in (0, 1):
        B[OFF[n + 1] + 2], B[OFF[n + 1] + 4], B[OFF[n + 1] + 6] = R[n]
    B[OFF[3] + 3], B[OFF[3] + 5], B[OFF[3] + 7] = R[2][0], R[2][1], -R[2][2]
    return A, B, [1, 0, -1] + [0] * 24


def sinv(x):
    q = F(x.a * x.a - S.D * x.b * x.b)
    i = F(q.denominator, q.numerator)
    return S(x.a * i, -x.b * i)


class T4:
    """Q(sqrt2329)[s,t,l,k] with s^2, t^2, l^2, k^2 given positive elements: every identity here holds in R"""
    SQ = ()

    def __init__(self, t):
        self.t = {m: v for m, v in t.items() if not (v == 0)}

    @staticmethod
    def lift(x):
        return x if isinstance(x, T4) else T4({0: S.lift(x)})

    def __add__(self, o):
        r = dict(self.t)
        for m, v in T4.lift(o).t.items():
            r[m] = r.get(m, 0) + v
        return T4(r)

    __radd__ = __add__

    def __neg__(self):
        return T4({m: -v for m, v in self.t.items()})

    def __sub__(self, o):
        return self + (-T4.lift(o))

    def __mul__(self, o):
        r = {}
        for m, v in self.t.items():
            for n, w in T4.lift(o).t.items():
                z = v * w
                for i, q in enumerate(T4.SQ):
                    if m & n & (1 << i):
                        z = z * q
                r[m ^ n] = r.get(m ^ n, 0) + z
        return T4(r)

    __rmul__ = __mul__

    def __eq__(self, o):
        return not (self + T4.lift(o) * -1).t

    __hash__ = None


def part_g9_norm():
    v = [Poly.var(i) for i in range(12)]
    s, R = v[:3], [v[3:6], v[6:9], v[9:12]]
    A, B, C = family(s, R)
    CHECK("N.family_consists_of_trace0_det0_elements", ip(P(A, A), A) == 0 and ip(P(B, B), B) == 0 and tr(A) == 0 and tr(B) == 0,
          "tr X = tr X^3 = 0, so tr X^2 = 2 makes X spin-1")
    g, q = G9x128(A, B, C), Q128(A, B, C)
    dt = det3(R)
    CHECK("N.Q8=4_s1_s2_s3_det(R)", q == s[0] * s[1] * s[2] * dt * 512)
    CHECK("N.diag_G9=Q8(1,4,1)", g[0] == q and g[1] == q * 4 and g[2] == q)
    lhs = ip(g, g)
    Gm = [[dot(R[i], R[j]) for j in range(3)] for i in range(3)]
    val = norm_formula(s, Gm, dt * dt)
    CHECK("N.|G9|^2_formula_in_terms_of_s_and_the_Gram_matrix_RR^T", lhs == val * (128 * 128), "monomials in 12 variables", len(lhs.t))
    # symmetric sub-family: s1=s3, s1^2=x=(1-y)/2, s2^2=y; Gram: S11=S33=a=(1-b)/2, S22=b, S12=-S23=p, S13=z
    s_, t_, a, b, p, z = (Poly.var(i) for i in range(6))
    f = norm_formula([s_, t_, s_], [[a, p, z], [p, b, -p], [z, -p, a]], det3([[a, p, z], [p, b, -p], [z, -p, a]]))
    x, y = s_ * s_, t_ * t_
    st = s_ * t_
    want = 32 * x * y * (11 * a * a * b * x + 2 * a * a * b * y + 2 * a * b * b * x + 4 * a * b * p * st
                         + 2 * a * b * z * x - 20 * a * p * p * x - 2 * a * p * p * y - 2 * b * p * p * x
                         - 9 * b * z * z * x - 4 * p * p * p * st - 20 * p * p * z * x)
    CHECK("N.symmetric_subfamily_formula", f == want)
    # substitute p = s t w, everything becomes a polynomial in (y, b, w, z); 2x = 1-y, 2a = 1-b
    y, b, w, z = (Poly.var(i) for i in range(4))
    x2, a2 = 1 - y, 1 - b                       # x2 = 2x, a2 = 2a ; h = 8 * |G9|^2
    h = 16 * x2 * y * (11 * a2 * a2 * b * x2 + 4 * a2 * a2 * b * y + 4 * a2 * b * b * x2 + 8 * a2 * b * w * x2 * y
                       + 4 * a2 * b * z * x2 - 20 * a2 * w * w * x2 * x2 * y - 4 * a2 * w * w * x2 * y * y
                       - 4 * b * w * w * x2 * x2 * y - 36 * b * z * z * x2 - 8 * w * w * w * x2 * x2 * y * y
                       - 40 * w * w * z * x2 * x2 * y)
    sub, n, even = Poly(), 0, True              # complete formal substitution, monomial by monomial
    for mon, cf in f.t.items():
        e = [(mon >> (BITS * i)) & 31 for i in range(6)]
        even = even and (e[0] + e[4]) % 2 == 0 and (e[1] + e[4]) % 2 == 0
        i, j = (e[0] + e[4]) // 2, (e[1] + e[4]) // 2              # powers of x and y after p = s t w
        term = Poly({0: F(8 * cf, 2 ** (i + e[2]))})
        for base, k in ((x2, i), (y, j), (a2, e[2]), (b, e[3]), (w, e[4]), (z, e[5])):
            for _ in range(k):
                term = term * base
        sub = sub + term
        n += 1
    CHECK("N.reduced_polynomial_is_the_full_formal_substitution", even and sub == h, "%d monomials in (y,b,w,z)" % len(h.t), n)
    pt = critical_point()
    grad = [S.lift(h.diff(n).at(pt)) == 0 for n in range(4)]
    CHECK("N.critical_equations_vanish_exactly_in_Q(sqrt2329)", h == sub and all(grad) and 288 * pt[0] * pt[0] - 369 * pt[0] + 100 == 0,
          "y = b = (123 - sqrt2329)/192, a root of 288 y^2 - 369 y + 100; the polynomial is compared again where it is used", len(grad))
    val = S.lift(h.at(pt)) * F(1, 8)
    CHECK("N.critical_value_minimal_polynomial", h == sub and 272097792 * val * val - 4054293 * val - 128000000 == 0
          and val.sign() == 1 and val == S(F(50053, 6718464), F(95489, 6718464)), "v = %s + %s sqrt2329" % (val.a, val.b))
    # explicit Hermitian witness, evaluated through the ORIGINAL definition of G9
    y, _, w, z = pt
    x, m = (1 - y) * F(1, 2), (1 - 10 * w * w) * F(1, 9)
    l2 = 1 - w * w
    nl = -w * (1 + m) * sinv(l2)               # n = nl * l
    k2 = 1 - m * m - nl * nl * l2
    T4.SQ = (x, y, l2, k2)
    CHECK("N.the_square_roots_in_the_witness_are_real", all(S.lift(t).sign() == 1 for t in T4.SQ), "exact signs of the radicands", len(T4.SQ))
    s_, t_, l_, k_ = (T4({1 << i: S(1)}) for i in range(4))
    R = [[s_, 0, 0], [t_ * w, l_ * t_, 0], [s_ * m, s_ * l_ * nl, s_ * k_]]
    A, B, C = family([s_, t_, s_], [[T4.lift(c) for c in r] for r in R])
    g, r = G9x128(A, B, C), []
    for X in (A, B, C):
        sq = P(X, X)
        r.append(T4.lift(tr(X)) == 0 and T4.lift(ip(X, X)) == 2 and T4.lift(ip(sq, X)) == 0 and veq(P(X, sq), scal(4, X)))
    CHECK("N.witness_elements_are_spin-1", all(r), "tr X = 0, tr X^2 = 2, tr X^3 = 0, X^3 = X", len(r))
    CHECK("N.|G9|^2=v_at_the_explicit_Hermitian_witness", T4.lift(ip(g, g)) == val * (128 * 128),
          "direct evaluation of McCrimmon's G9")
    a0 = add(scal(3, P(A, A)), scal(tr(P(A, A)), ID), -1)      # 6 (A^2)_0
    c0 = add(scal(3, P(C, C)), scal(tr(P(C, C)), ID), -1)
    CHECK("N.witness_frames_are_not_unbiased", T4.lift(ip(a0, c0)) == (y - F(1, 3)) * 36 and (y - F(1, 3)).sign() == 1,
          "<(A^2)_0,(C^2)_0> = y - 1/3 != 0")
    CHECK("N.sup|G9|^2>=v>160/243_so_the_Q8_maximiser_is_not_a_G9_norm_maximiser",
          (val - F(160, 243)).sign() == 1 and (val - F(69336, 100000)).sign() == 1 and (val - F(69337, 100000)).sign() == -1,
          "v > 160/243 exactly and 0.69336 < v < 0.69337 on the checked family: the supremum is bounded below by v, "
          "so the Q8-maximiser orbit (value 160/243) is not a G9-norm maximiser; uniqueness of the maximising orbit "
          "is NOT established here and remains conjectural")


def norm_formula(s, G, d2):
    s1, s2, s3 = s
    (S11, S12, S13), (_, S22, S23), (_, _, S33) = G

    def n2(c):
        r = 0
        for i in range(3):
            for j in range(3):
                r = r + c[i] * c[j] * G[i][j]
        return r
    q2 = 16 * s1 * s1 * s2 * s2 * s3 * s3 * d2
    c2 = s2 * s2 * d2 * (16 * s2 * s2 * (s1 * s1 + s3 * s3) + 4 * (s1 * s1 + s3 * s3) * (s1 * s1 + s3 * s3))
    v1 = (4 * s1 * s2 * (s3 * S22 - s2 * S23), 4 * s1 * s2 * (s2 * S13 - s3 * S12), 0 * s1)
    v2 = (-2 * s1 * s2 * (s3 * S12 + s1 * S23), 2 * s2 * (s1 * s3 * (S11 + S33) + (s1 * s1 + s3 * s3) * S13),
          -2 * s2 * s3 * (s1 * S23 + s3 * S12))
    v3 = (0 * s1, 4 * s2 * s3 * (s2 * S13 + s1 * S23), -4 * s2 * s3 * (s2 * S12 + s1 * S22))
    return 18 * q2 + 2 * (c2 + n2(v1) + n2(v2) + n2(v3))


def critical_point():
    # w = (50 - sqrt2329)/19 solves 19 w^2 - 100 w + 9 = 0;  dh/dw = 0 then gives 18 z = 1 - y - 10 (1 - y) w^2
    y = Y0
    w = S(F(50, 19), F(-1, 19))
    z = (10 * w * w * (y - 1) - y + 1) * F(1, 18)
    return [y, y, w, z]


# ------------------------------------------------------------------ U: low-degree uniqueness of Q8
def twisted(a, b, c):
    """64 * 128 f, f(A,B,C) = Q8(A, [L_A, L_C]B, C): F4-invariant of multidegree (6,3,6), zero on H3(H)^3.
    The bracket [L_A,L_C]B has multidegree (1,1,1) and Q8 is cubic in its middle argument, so the total
    multidegree is (3+3, 3, 3+3) = (6,3,6)."""
    return Q128(a, add(P(a, P(c, b)), P(c, P(a, b)), -1), c)


def part_unique_proof():
    A, B, C = [0] * 27, [0] * 27, [1, 0, -1] + [0] * 24
    A[3], A[11], A[20] = 1, 1, 1
    B[5], B[15], B[25] = 1, 1, 1               # (e2, e4, e6)
    CHECK("U.counterexample_without_degree_restriction", Q128(A, B, C) == 0 and F(twisted(A, B, C), 64 * 128) == F(-1, 4),
          "A = (0|1,1,e1), B = (0|e2,e4,e6), C = diag(1,0,-1): Q8 = 0 but Q8(A,[L_A,L_C]B,C) = -1/4, so f != beta(A,C) Q8")
    f0 = F(twisted(A, B, C), 64 * 128)
    CHECK("U.counterexample_multidegree_(6,3,6)_exact_homogeneity",
          Q128(A, B, C) == 0 and f0 == F(-1, 4)
          and F(twisted([t * 2 for t in A], B, C), 64 * 128) == 64 * f0 == F(-16)
          and F(twisted(A, [t * 2 for t in B], C), 64 * 128) == 8 * f0 == F(-2)
          and F(twisted(A, B, [t * 2 for t in C]), 64 * 128) == 64 * f0 == F(-16),
          "exact rational homogeneity: f(2A,B,C) = 2^6 f = -16, f(A,2B,C) = 2^3 f = -2, f(A,B,2C) = 2^6 f = -16 "
          "with f(A,B,C) = -1/4 != 0, confirming multidegree (6,3,6)", 3)
    rng, ok, n = LCG(41), True, 0
    for idx in ((0, 1, 2, 3), (0, 2, 4, 6)):
        for _ in range(2):
            X = [[t if i < 3 or (i - 3) % 8 in idx else 0 for i, t in enumerate(rng.vec())] for _ in range(3)]
            Y = add(P(X[0], P(X[2], X[1])), P(X[2], P(X[0], X[1])), -1)
            ok = ok and twisted(*X) == 0 and any(Y) and all(t == 0 for i, t in enumerate(Y) if i > 2 and (i - 3) % 8 not in idx)
            n += 1
    CHECK("U.counterexample_vanishes_on_quaternionic_triples", ok, "[L_A,L_C] preserves H3(H), where Q8 = 0", n)
    # step 1: SU(3)-invariants of degree <= 3 on three copies of C^3
    th = {(1, 0): 3, (-1, 1): 3, (0, -1): 3, (-1, 0): 3, (1, -1): 3, (0, 1): 3}
    h = [{(0, 0): F(1)}]
    for k in range(1, 4):
        r = {}
        for j in range(1, k + 1):
            for w, m in th.items():
                for z, c in h[k - j].items():
                    key = (z[0] + j * w[0], z[1] + j * w[1])
                    r[key] = r.get(key, 0) + F(m * c, k)
        h.append(r)
    alt = (((0, 0), 1), ((2, -1), -1), ((-1, 2), -1), ((3, 0), 1), ((0, 3), 1), ((2, 2), -1))
    dims = [sum(e * r.get(w, 0) for w, e in alt) for r in h]
    CHECK("U.step1_SU(3)-invariants_of_degree_0..3_are_1,Gram,det", dims == [1, 0, 9, 2],
          "dimensions %s = constants; none; 9 real Gram entries; Re det, Im det" % ", ".join(str(d) for d in dims), len(dims))
    # step 2: rank-one colour matrices are quaternionic and detect all Gram terms
    clos = all(OT[i][j][1] in idx for idx in ((0, 1, 2, 3), (0, 2, 4, 6)) for i in idx for j in idx)
    lam = [(1, 0), (0, 1), (1, 1)]
    rows = []
    for l in itertools.product([(0, 0)] + lam, repeat=3):
        rows.append([t for i in range(3) for j in range(i + 1) for t in cmul(l[i], (l[j][0], -l[j][1]))])
    CHECK("U.step2_rank_one_colour_matrices_span_the_Gram_terms", clos and rank_q(rows) == 9,
          "B with z_k in C e2 lies in H3(1,e1,e2,e3), where the invariant vanishes", rank_q(rows))
    dm = cdet(color(B))
    CHECK("U.step3_real_A_and_C_with_B=(0|e2,e4,e6)_quaternionic_det_M=1", clos and dm == (1, 0), "kills the Re det coefficient for real A")
    flip = [1, -1, 1, -1, 1, -1, 1, -1]        # e1 -> -e1, e2, e4 fixed
    ok = all(flip[i] * flip[j] == flip[OT[i][j][1]] for i in range(8) for j in range(8))
    ok = ok and is_automorphism([scal(1 if i < 3 else flip[(i - 3) % 8], E(i)) for i in range(27)]) == 729
    X = [Poly.var(i) for i in range(27)]
    d1, d2 = cdet(color(X)), cdet(color([t * (1 if i < 3 else flip[(i - 3) % 8]) for i, t in enumerate(X)]))
    CHECK("U.step4_reversal_of_e1_conjugates_M_and_A", ok and d2[0] == d1[0] and d2[1] == -d1[1],
          "kills the Im det coefficient for real A; makes the Re det coefficient even and the Im det coefficient odd in v")
    p, q = Poly.var(27), Poly.var(28)          # phi_u for u = p + q e1
    u, N = [p, q] + [0] * 6, p * p + q * q
    Y = X[:3] + omul(u, X[3:11]) + omul(X[11:19], u) + omul(omul(oconj(u), X[19:27]), oconj(u))
    d3, a1, a3 = cdet(color(Y)), triple_im(X), triple_im(Y)
    CHECK("U.step5_divisibility_by_stv_diagonal_phases_preserve_det_M_and_a1a2a3",
          d3 == (d1[0] * N * N, d1[1] * N * N) and a3 == (a1[0] * N * N, a1[1] * N * N),
          "phi_u with u in C, symbolic; if one slot of A is 0 the other two can be made real, so p and q are divisible by stv")
    cub = [e for e in itertools.product(range(4), repeat=3) if sum(e) == 3]
    rows = []
    for i, j in ((0, 1), (0, 2), (1, 2)):      # cubic polynomials in c vanishing on c_i = c_j
        k = 3 - i - j
        rows += [[1 if (e[i] + e[j], e[k]) == (m, 3 - m) else 0 for e in cub] for m in range(4)]
    vdim = len(cub) - rank_q(rows)
    CHECK("U.step6_divisibility_by_Delta(C)_coincident_eigenvalues", vdim == 1 and len(cub) == 10 and len(rows) == 12,
          "the cubics in c vanishing on all three coincidence hyperplanes c_i = c_j form the one-dimensional Delta(C) line",
          len(rows))
    res, seen = [], {3: 0, 4: 0}
    for deg in (3, 4):
        p_, q_ = [], []
        for e in itertools.product(range(deg + 1), repeat=7):              # d1,d2,d3,s,t,u,v
            if sum(e) != deg:
                continue
            seen[deg] += 1
            s, t, uu, vv = e[3:]
            if s and t and vv and s % 2 == t % 2 == (uu + vv) % 2:         # divisible by stv, invariant under sign changes
                (q_ if vv % 2 else p_).append(e)
        res.append((vdim * len(p_), vdim * len(q_), sorted(e[:3] for e in q_)))
    CHECK("U.step7_degree_(3,3,3)_multiplier_space_is_const", res[0] == (0, 1, [(0, 0, 0)]),
          "multiples of s t v Delta(C): at multidegree (3,3,3) the multiplier is a constant", seen[3])
    cy = rank_q([[1, -1, 0], [0, 1, -1], [-1, 0, 1]])
    c = [Poly.var(i) for i in range(3)]
    Z = cyc_map(X)
    d4, a4 = cdet(color(Z)), triple_im(Z)
    CHECK("U.step8_degree_(4,3,3)_multiplier_space_is_tr(A)", res[1] == (0, 3, [(0, 0, 1), (0, 1, 0), (1, 0, 0)])
          and cy == 2 and d4 == d1 and a4 == a1 and vandermonde([c[1], c[2], c[0]]) == vandermonde(c),
          "stv Delta(C) times a linear form in d1, d2, d3; sign symmetry removes s, t, u, v and the cyclic permutation "
          "(which preserves det M_B, Im(a1a2a3) and Delta(C)) forces beta1 = beta2 = beta3, leaving tr(A) Q8", seen[4])


# dimensions of the F4-invariants of multidegree (a,b,c) on three TRACELESS elements (a >= b >= c; symmetric in a,b,c)
INV_DIMS = {(0, 0, 0): 1, (1, 0, 0): 0, (1, 1, 0): 1, (1, 1, 1): 1, (2, 0, 0): 1, (2, 1, 0): 1, (2, 1, 1): 3, (2, 2, 0): 3,
            (2, 2, 1): 6, (2, 2, 2): 16, (3, 0, 0): 1, (3, 1, 0): 1, (3, 1, 1): 4, (3, 2, 0): 3, (3, 2, 1): 9, (3, 2, 2): 23,
            (3, 3, 0): 5, (3, 3, 1): 14, (3, 3, 2): 40, (3, 3, 3): 77, (4, 0, 0): 1, (4, 1, 0): 2, (4, 1, 1): 5, (4, 2, 0): 5,
            (4, 2, 1): 13, (4, 2, 2): 37, (4, 3, 0): 6, (4, 3, 1): 23, (4, 3, 2): 64, (4, 3, 3): 126}
PRIME = (1 << 61) - 1


class Echelon:
    """rank over the field with PRIME elements: a lower bound for the rank over Q"""

    def __init__(self):
        self.p = {}

    def add(self, row):
        for c in range(len(row)):
            if row[c]:
                q = self.p.get(c)
                if q is None:
                    i = pow(row[c], -1, PRIME)
                    self.p[c] = [a * i % PRIME for a in row]
                    return True
                f = row[c]
                row = [(a - f * b) % PRIME for a, b in zip(row, q)]
        return False


def pick(rng, items, k):
    items, out = items[:], []
    while items and len(out) < k:
        out.append(items.pop(rng.z(10 ** 9) % len(items)))
    return out


def part_unique_rank():
    """restriction of invariants from J3(O)_0 to H3(H)_0, all 80 multidegrees <= (4,3,3).
    dim Inv is an upper bound for the rank of any family; mod-p ranks are lower bounds, so equality is rigorous."""
    NPT, rng = 130, LCG(77)
    pts = []
    for quat in (False, True):
        for _ in range(NPT):
            X = []
            for _ in range(3):
                w = [rng.z(50) if i < 3 or not quat or (i - 3) % 8 < 4 else 0 for i in range(27)]
                w[2] = -w[0] - w[1]
                X.append(w)
            pts.append(X)
    degs = sorted(itertools.product(range(5), range(4), range(4)), key=lambda d: (sum(d), d))

    def sub(d, e):
        return tuple(x - y for x, y in zip(d, e))

    def splits(d):
        return [(e, sub(d, e)) for e in degs if any(e) and min(sub(d, e)) >= 0 and e <= sub(d, e)]
    words = {(1, 0, 0): ["a"], (0, 1, 0): ["b"], (0, 0, 1): ["c"]}         # sampled Jordan monomials
    for d in degs:
        if 2 <= sum(d) <= 5:
            words[d] = pick(rng, [(x, y) for e, f in splits(d) for x in words[e] for y in words[f]], 6)
    vals = []
    for X in pts:
        ev = dict(zip("abc", X))
        for d in degs:
            if 2 <= sum(d) <= 5:
                for w in words[d]:
                    ev[w] = [t % PRIME for t in P(ev[w[0]], ev[w[1]])]
        vals.append(ev)
    basis, table, short, seen = {(0, 0, 0): [[1] * (2 * NPT)]}, {(0, 0, 0): 0}, [], 1
    conn = {}
    for d in degs:
        if not any(d):
            continue
        prs = [(x, y) for e, f in splits(d) if max(sum(e), sum(f)) <= 5 and abs(sum(e) - sum(f)) < 2 for x in words[e] for y in words[f]]
        conn[d] = [[ip(v[x], v[y]) % PRIME for v in vals] for x, y in pick(rng, prs, 24)]        # <word, word>
        n = INV_DIMS[tuple(sorted(d, reverse=True))]
        ech, rows = Echelon(), []
        cand = ([a * b % PRIME for a, b in zip(x, y)] for e in degs if e in conn and min(sub(d, e)) >= 0
                for x in conn[e] for y in basis[sub(d, e)])
        while len(rows) < n:
            c = next(cand, None)
            if c is None:
                break
            if ech.add(c[:NPT]):
                rows.append(c)
        basis[d] = rows
        if len(rows) != n:
            short.append(d)
        q = Echelon()
        table[d] = n - sum(q.add(r[NPT:]) for r in rows)
        seen += 1
    CHECK("U.trace_polynomials_span_all_invariants_up_to_degree_(4,3,3)", len(pts) == 260 and short == [] and seen == 80,
          "rank = dim Inv at every multidegree on all 260 points (130 Albert + 130 quaternionic); "
          "e.g. 77 at (3,3,3), 126 at (4,3,3)", seen)
    ker = {d: k for d, k in table.items() if k}
    CHECK("U.restriction_to_H3(H)_loses_exactly_one_dimension,_at_(3,3,3)", ker == {(3, 3, 3): 1} and tuple(sorted(table)) == tuple(sorted(degs)),
          "kernel dimensions on traceless triples: %s; hence span(Q8) at (3,3,3), span(tr(A) Q8) at (4,3,3) on J3(O)^3" % ker, len(table))


# ------------------------------------------------------------------ C: coordinate-free formulas
def tl_pair(X):
    """(3 X_0, 54 (X_0^2)_0) for ARBITRARY X, X_0 = traceless part"""
    x = add(scal(3, X), scal(tr(X), ID), -1)
    s = P(x, x)
    return x, add(scal(3, s), scal(tr(s), ID), -1)


SCALE_C = 27 ** 4                              # (3*54)^3 / 6^3 * 27


def cross(x, y):
    """Freudenthal product x cross y = 2 xoy - tr(x) y - tr(y) x + (tr x tr y - <x,y>) I"""
    r = add(add(P(x, y), scal(tr(x), y), -1), scal(tr(y), x), -1)
    return add(r, scal(tr(x) * tr(y) - ip(x, y), ID))


def alternate(a, b, c, which="TDN"):
    """signed sums over (a,a'),(b,b'),(c,c') swaps: raw T, D, N"""
    T, D, N = 0, 0, 0
    for i, j, k in itertools.product((0, 1), repeat=3):
        s = 1 - 2 * ((i + j + k) % 2)
        x, y, z = (a[i], b[j]), (b[1 - j], c[k]), (c[1 - k], a[1 - i])
        D = D + ip(*x) * ip(*y) * ip(*z) * s
        if "T" in which:
            T = T + ip(P(P(*x), P(*y)), P(*z)) * s
        if "N" in which:
            N = N + ip(cross(cross(*x), cross(*y)), cross(*z)) * s
    return T, D, N


def part_free_jordan():
    A, B, C = slice_vars()
    n = slice_domain(A, B, C)
    CHECK("C.Jordan_formula_domain_is_the_whole_39-variable_slice", n == 39, "arbitrary traces", n)
    q = Q128(A, B, C)
    T, D, _ = alternate(tl_pair(A), tl_pair(B), tl_pair(C), "TD")
    dom = slice_domain(A, B, C)        # re-validate the exact operands evaluated above, after construction
    CHECK("C.Q8=2_Alt<(aob)o(b'oc),c'oa'>+(3/4)_Alt<a,b><b',c><c',a'>", dom == 39 and SCALE_C * q == 2 * T + 12 * D and len(q.t) == 576,
          "polynomial identity in 39 variables; a = A0, a' = (A0^2)_0, Alt = signed sum over a<->a', b<->b', c<->c'", len(q.t))


def part_free_freudenthal():
    A, B, C = slice_vars()
    n = slice_domain(A, B, C)
    CHECK("C.Freudenthal_formula_domain_is_the_whole_39-variable_slice", n == 39, "arbitrary traces", n)
    q = Q128(A, B, C)
    _, D, N = alternate(tl_pair(A), tl_pair(B), tl_pair(C), "N")
    dom = slice_domain(A, B, C)        # re-validate the exact operands evaluated above, after construction
    CHECK("C.Q8=(1/8)_Alt_N(axb,b'xc,c'xa')+(1/2)_Alt<a,b><b',c><c',a'>", dom == 39 and SCALE_C * q == 2 * N + 8 * D and len(q.t) == 576,
          "polynomial identity in 39 variables; N(X,Y,Z) = <X cross Y, Z>", len(q.t))


def part_free_generic():
    rng = LCG(31)
    ok, vals, n = True, [], 0
    for X in dense_triples(rng, 3) + dense_triples(rng, 2, True):
        q = Q128(*X)
        T, D, N = alternate(*[tl_pair(x) for x in X])
        vals.append((T, D))
        ok = ok and q != 0 and SCALE_C * q == 2 * T + 12 * D and SCALE_C * q == 2 * N + 8 * D
        n += 1
    CHECK("C.both_formulas_on_dense_off-slice_triples_with_nonzero_traces", ok, "integer and rational", n)
    CHECK("C.the_two_invariants_are_independent", vals[0][0] * vals[1][1] != vals[0][1] * vals[1][0])
    X = [[t if n < 3 or (n - 3) % 8 < 2 else 0 for n, t in enumerate(x)] for x in dense_triples(rng, 1)[0]]
    T, D, N = alternate(*[tl_pair(x) for x in X])      # an H3(C) triple: Q8 = 0 but T, D do not vanish separately
    CHECK("C.on_H3(C)_T=-6D!=0,_so_Q8_is_the_only_s-identity_in_the_span", T == -6 * D and N == -4 * D and D != 0)
    x = [Poly.var(i) for i in range(27)]
    s, r = P(x, x), []
    for i in range(27):
        y = E(i)
        r.append(all(t == 0 for t in add(P(x, P(s, y)), P(s, P(x, y)), -1)))
    CHECK("C.[L_A,L_A^2]=0_so_A^A^2_has_no_52-component", all(r), "symbolic in all 27 coordinates of A, on every basis element", len(r))


# ------------------------------------------------------------------ F: F4 characters; weights in doubled orthogonal coordinates
def ch_mul(x, y):
    r = {}
    for (a, b, c, d), m in x.items():
        for (e, f, g, h), n in y.items():
            k = (a + e, b + f, c + g, d + h)
            r[k] = r.get(k, 0) + m * n
    return r


def ch_psi(x, k):
    return {tuple(k * t for t in a): m for a, m in x.items()}


def ch_lin(den, *terms):
    r = {}
    for c, x in terms:
        for a, m in x.items():
            r[a] = r.get(a, 0) + c * m
    if any(m % den for m in r.values()):
        CHECK("F.integrality", False)
    return {a: m // den for a, m in r.items() if m}


RHO = (11, 5, 3, 1)


def weyl_orbit():
    simple = ((0, 2, -2, 0), (0, 0, 2, -2), (0, 0, 0, 2), (1, -1, -1, -1))
    orb, st = {RHO: 1}, [RHO]
    while st:
        v = st.pop()
        for a in simple:
            n, d = sum(x * x for x in a), sum(x * y for x, y in zip(v, a))
            w = tuple(x - 2 * d * y // n for x, y in zip(v, a))
            if w not in orb:
                orb[w] = -orb[v]
                st.append(w)
    return orb


def inv_dim(orb, big, small):
    """dim of invariants in (virtual) character big*small: sum_w eps(w) mult(rho - w rho)"""
    t = 0
    for (a, b, c, d), e in orb.items():
        p, q, r, s = RHO[0] - a, RHO[1] - b, RHO[2] - c, RHO[3] - d
        t += e * sum(m * big.get((p - i, q - j, r - k, s - l), 0) for (i, j, k, l), m in small.items())
    return t


def cubes(orb, x):
    """dims of invariants in x^3, Lambda^3 x, S^3 x"""
    a = inv_dim(orb, ch_mul(x, x), x)
    b = inv_dim(orb, ch_psi(x, 2), x)
    c = inv_dim(orb, ch_psi(x, 3), {(0, 0, 0, 0): 1})
    return a, F(a - 3 * b + 2 * c, 6), F(a + 3 * b + 2 * c, 6)


def f4_weights():
    """weight multiplicities of the 26 and the 52"""
    short = [tuple(2 * s if i == k else 0 for i in range(4)) for k in range(4) for s in (1, -1)]
    short += list(itertools.product((1, -1), repeat=4))
    w26 = {a: 1 for a in short}
    w26[(0, 0, 0, 0)] = 2
    ad = {a: 1 for a in short}
    ad.update({a: 1 for a in itertools.product((-2, 0, 2), repeat=4) if sum(abs(t) for t in a) == 4})
    ad[(0, 0, 0, 0)] = 4
    return w26, ad


def sym_powers(w, m):
    """characters of S^0..S^m by Newton's identities"""
    h = [{(0, 0, 0, 0): 1}]
    for n in range(1, m + 1):
        h.append(ch_lin(n, *[(1, ch_mul(ch_psi(w, j), h[n - j])) for j in range(1, n + 1)]))
    return h


def part_characters():
    orb = weyl_orbit()
    CHECK("F.Weyl_group_order_1152", len(orb) == 1152 and sum(orb.values()) == 0, "", len(orb))
    w26, ad = f4_weights()
    one = {(0, 0, 0, 0): 1}
    s2, s3 = sym_powers(w26, 3)[2:]
    CHECK("F.one_quadratic_and_one_cubic_invariant_on_26", inv_dim(orb, s2, one) == 1 and inv_dim(orb, s3, one) == 1,
          "dim S^3(26) = %d" % sum(s3.values()), 2)
    pos = [a for a in ad if sum(x * y for x, y in zip(a, RHO)) > 0]
    CHECK("F.rho_is_half_the_sum_of_the_24_positive_roots", len(pos) == 24
          and tuple(sum(a[i] for a in pos) for i in range(4)) == tuple(2 * t for t in RHO), "doubled coordinates", len(pos))
    l2 = ch_lin(2, (1, ch_mul(w26, w26)), (-1, ch_psi(w26, 2)))
    w273 = ch_lin(1, (1, l2), (-1, ad))
    dims = [sum(w.values()) for w in (w26, ad, w273)]
    CHECK("F.Lambda^2(26)=52+273_as_characters", dims == [26, 52, 273] and min(w273.values()) > 0, "", len(dims))
    ends = [inv_dim(orb, w, w) for w in (w26, ad, w273)]
    CHECK("F.26,_52_and_273_are_irreducible", ends == [1, 1, 1] and inv_dim(orb, w26, ad) == 0, "dim End = 1 for each", len(ends))
    r = cubes(orb, s3)
    CHECK("F.dim_Inv(S3xS3xS3)=77_and_dim_Inv(Lambda^3_S^3(26))=8", r == (77, 8, 23), "(all, alternating, symmetric) = (%s, %s, %s)" % r, len(r))
    r = cubes(orb, w273)
    CHECK("F.dim_Inv(273^3)=2,_both_alternating", r == (2, 2, 0), "A0 ^ (A0^2)_0 lies in 273: the two forms in C span it", len(r))


def part_inv_dims():
    orb, S_ = weyl_orbit(), sym_powers(f4_weights()[0], 4)
    want = {(a, b, c) for a in range(5) for b in range(min(a, 3) + 1) for c in range(b + 1)}
    r, evals = [], set()
    for (a, b, c), n in INV_DIMS.items():
        big, small = ch_mul(S_[a], S_[b]), S_[c]      # the exact operands about to be evaluated
        evals.add((tuple(sorted(big.items())), tuple(sorted(small.items()))))
        r.append(inv_dim(orb, big, small) == n)
    CHECK("F.table_of_invariant_dimensions_up_to_degree_(4,3,3)", set(INV_DIMS) == want and all(r)
          and len(evals) == 30 and len(r) == 30,
          "dim (S^a x S^b x S^c)^F4 on 26, a >= b >= c; all 30 distinct multidegrees evaluated", len(r))


# ------------------------------------------------------------------ normalization scale cross-check
def part_norm_scale():
    """Report BOTH G8 scales side by side and pin the canonical(1) triple, so the standard X o Y convention
    cannot be confused with McCrimmon's doubled {x,y} = xy+yx convention.
    Raw integer vector G8x128 = 128 * G8_std (standard, = grad_C Q8) = 64 * G8_McCrimmon (= 2 * G8_std).
    Standard scale (G8_std = G8x128/128):       <G8_std,C> = 3 Q8,  sup |G8_std|^2 = 8/81.
    McCrimmon scale (G8_McCrimmon = G8x128/64): <G8_McCrimmon,C> = 6 Q8,  sup |G8_McCrimmon|^2 = 32/81.
    The proved sup|Q8| = 4/27, the 13 octonionic MUBs and the G9 identities are unchanged by this relabel."""
    A, B, C = witness_K()                       # normalized canonical triple, Q8 = +4/27
    q8 = K.lift(Q128(A, B, C)) * F(1, 128)      # Q8 = 4/27 (rational)
    g_raw = G8x128(A, B, C)                     # raw vector = 128 * G8_std
    g_std = scal(F(1, 128), g_raw)              # standard scale G8_std = grad_C Q8
    g_mcc = scal(F(1, 64), g_raw)               # McCrimmon doubled scale = 2 * G8_std
    CHECK("N.standard_scale_<G8_std,C>=3_Q8_and_|G8_std|^2=8/81_at_the_canonical_triple",
          K.lift(ip(g_std, C)) == 3 * q8 and K.lift(ip(g_std, g_std)) == F(8, 81)
          and veq(g_std, scal(F(1, 128), grad128(A, B, C))),
          "standard X o Y convention: G8_std = G8x128/128 = grad_C Q8; <G8_std,C> = 3 Q8 and |G8_std|^2 = 8/81", 3)
    CHECK("N.mccrimmon_scale_<G8_McCrimmon,C>=6_Q8_and_|G8_McCrimmon|^2=32/81_equals_2x_vector_4x_norm2",
          K.lift(ip(g_mcc, C)) == 6 * q8 and K.lift(ip(g_mcc, g_mcc)) == F(32, 81)
          and veq(g_mcc, scal(2, g_std)),
          "McCrimmon doubled convention: G8_McCrimmon = G8x128/64 = 2 G8_std; <.,C> = 6 Q8, |.|^2 = 32/81 = 4x standard", 3)
    Ai = [0] * 27                               # unnormalized integer canonical(1) triple
    Ai[3], Ai[11], Ai[20] = 1, 1, 1             # A = (0 | 1, 1, e1)
    Bi = [0] * 27
    Bi[5], Bi[15], Bi[26] = -1, -1, -1          # B = -(0 | e2, e4, e7)
    Ci = [1, 0, -1] + [0] * 24                  # C = diag(1, 0, -1)
    q128i = Q128(Ai, Bi, Ci)                    # integer, = 512 (= 128 * 4)
    g_rawi = G8x128(Ai, Bi, Ci)                 # integer raw vector = 128 * G8_std
    CHECK("N.canonical1_Q128=512_|G8_std|^2=72_<G8_std,C>=12=3_Q8_and_G8x128==grad128",
          q128i == 512 and ip(g_rawi, g_rawi) == 128 * 128 * 72 and ip(g_rawi, Ci) == 3 * q128i
          and ip(g_rawi, Ci) == 128 * 12 and veq(g_rawi, grad128(Ai, Bi, Ci)),
          "unnormalized integer canonical triple: Q8 = 4, |G8_std|^2 = 72, <G8_std,C> = 12 = 3 Q8; kills any silent rescale", 5)


# ================================================================== driver
PARTS = [("hygiene", part_hygiene), ("algebra", part_algebra), ("reduction", part_reduction), ("mub_frames", part_mub_frames),
         ("triples", part_triples), ("stabilisers", part_stabilisers), ("moduli", part_moduli), ("special", part_special),
         ("g9_pairings", part_g9_pairings), ("g9_structure", part_g9_structure), ("g9_from_g8", part_g9_from_g8),
         ("g9_generic", part_g9_generic), ("g9_norm", part_g9_norm), ("unique_proof", part_unique_proof),
         ("unique_rank", part_unique_rank), ("free_jordan", part_free_jordan), ("free_freudenthal", part_free_freudenthal),
         ("free_generic", part_free_generic), ("characters", part_characters), ("inv_dims", part_inv_dims),
         ("norm_scale", part_norm_scale)]

# the fixed table: (part, ((check, number of items it must visit), ...)), in order
EXPECTED_CHECKS = (
    ("hygiene", (
        ("H.no_bare_asserts_no_true_division_no_nonexact_literals", 1),
        ("H.no_banned_names", 1),
        ("H.stdlib_imports_only", 1),
        ("H.registry_of_parts_matches_the_table", 21),
        ("H.completeness_gate_rejects_every_single_tampering", 116),)),
    ("algebra", (
        ("A.octonion_norm_multiplicative_symbolic", 1),
        ("A.Jordan_table_equals_octonion_matrix_anticommutator", 729),
        ("A.trace_form_associative", 19683),
        ("A.Q8_definition_and_antisymmetry_on_dense_integer_triples", 3),)),
    ("reduction", (
        ("R.slot_map_phi_u_preserves_the_cubic_form", 512),
        ("R.plane_rotation_is_an_automorphism", 729),
        ("R.cyclic_permutation_and_sign_changes_are_automorphisms", 6561),
        ("R.step_2b_makes_slot_2_real_and_keeps_slot_1", 343),
        ("R.Aut(O)_is_transitive_on_S6_with_SU(3)_stabiliser", 21),
        ("R.discriminant_identity", 1),
        ("R.AM-GM_certificate", 1),
        ("R.Hadamard_inequality_with_remainder", 1),)),
    ("mub_frames", (
        ("M.27_homogeneous_elements_u_g^2=u_-g_and_u_-g=conj(u_g)", 27),
        ("M.Z3^3_grading_with_explicit_phases", 729),
        ("M.homogeneous_elements_orthogonal_norm_3", 729),
        ("M.13_points_of_PG(2,3)", 13),
        ("M.13_exact_Jordan_frames_over_Q(sqrt3)", 39),
        ("M.13_frames_PAIRWISE_MUTUALLY_UNBIASED", 702),
        ("M.traceless_planes_fill_J3(O)_0", 26),
        ("M.canonical_maximal_triple_is_three_of_the_13", 3),
        ("M.canonical_triple_has_Phi8=1/54", 1),
        ("M.H2(O)_has_9_MUB_frames", 9),)),
    ("triples", (
        ("T.index_set_is_all_286_triples", 286),
        ("T.54_Phi8(g,h,k)=det(g,h,k)_mod_3", 286),
        ("T.exactly_4_points_give_four_maximal_triples", 4),
        ("T.no_two_of_them_can_coexist_without_a_vanishing_triple", 6),
        ("T.PG(2,3)_has_234_four-arcs_and_no_five-arc", 1),
        ("T.rigidity_combinatorics_h+k=-g_iff_h=k=g", 512),
        ("T.colour_part_M3(C)=span_of_degrees_with_nonzero_B-exponent", 27),)),
    ("stabilisers", (
        ("S.canonical_triple_generates_J3(O)", 27),
        ("S.27_characters_are_automorphisms_fixing_every_frame_setwise", 27),
        ("S.labelled_frames_unlabelled_idempotents_order_108", 108),
        ("S.unordered_triple_of_frames_order_648", 648),
        ("S.cyclic_automorphism_(A,B,C)->(B,C,A)_exists", 729),
        ("S.the_four_extensions_form_one_orbit_with_isotropy_27", 4),
        ("S.tangent_characters_at_[1:1:1]", 26),)),
    ("moduli", (
        ("V.orbit_directions_span_f4", 52),
        ("V.all_grading_frames_outside_the_base_are_visited", 10),
        ("V.solution_space_smooth_of_dimension_12_at_[1:+-1:+-1]", 4),
        ("V.rank_drops_to_10_at_the_six_side_points", 6),
        ("V.explicit_non_grading_4th_frame_signed_values_(0,1,-1)", 3),
        ("V.reversing_that_frame_negates_the_values", 3),)),
    ("special", (
        ("G.G8_and_G9_vanish_in_the_free_associative_algebra", 1),
        ("G.H8_and_H9_are_the_expected_associative_words", 1),
        ("G.G8=G9=0_but_H9!=0_on_special_integer_instances", 8),
        ("G.G9_nonzero_on_J3(O)", 1),)),
    ("g9_pairings", (
        ("G.pairings_domain_is_the_whole_39-variable_slice", 39),
        ("R.Q8=2_Delta(C)_Im(a1a2a3)_Im_det_M_B_on_the_slice", 576),
        ("R.Q8_is_alternating_in_all_three_arguments", 2),
        ("R.Q8_is_invariant_under_scalar_shifts", 9),
        ("G.<G9,I>=6_Q8", 1),
        ("G.<G9,A>=4_tr(A)_Q8", 1),
        ("G.<G9,B>=4_tr(B)_Q8", 1),
        ("G.<G9,C>=0", 1),)),
    ("g9_structure", (
        ("G.gradient_domain_is_the_whole_39-variable_slice", 39),
        ("G.<G8x128,C>=3_Q128_standard_<G8_std,C>=3_Q8_and_<G8x128,A>=<G8x128,B>=<G8x128,I>=0", 1),
        ("G.G8x128=grad128_standard_G8_std=grad_C_Q8", 27),)),
    ("g9_from_g8", (
        ("G.structure_domain_is_the_whole_39-variable_slice", 39),
        ("G.G9=A.G8(B,C,A)+B.G8(C,A,B)-C.G8(A,B,C)", 27),)),
    ("g9_generic", (
        ("G.gradient_formula_oracle_in_every_coordinate", 27),
        ("G.identities_and_all_four_pairings_on_dense_off-slice_triples", 5),
        ("G.sup<G9,I>=8/9_attained_at_the_Q8_maximiser", 1),
        ("G.|G8|^2=32/81_at_the_Q8_maximiser", 1),
        ("G.polarisation_bound_arithmetic", 1),
        ("G.|G9|^2=160/243_at_the_Q8_maximiser", 1),
        ("G.G9=(4/9)(A^2+B^2-C^2)_at_the_Q8_maximiser", 1),)),
    ("g9_norm", (
        ("N.family_consists_of_trace0_det0_elements", 1),
        ("N.Q8=4_s1_s2_s3_det(R)", 1),
        ("N.diag_G9=Q8(1,4,1)", 1),
        ("N.|G9|^2_formula_in_terms_of_s_and_the_Gram_matrix_RR^T", 429),
        ("N.symmetric_subfamily_formula", 1),
        ("N.reduced_polynomial_is_the_full_formal_substitution", 11),
        ("N.critical_equations_vanish_exactly_in_Q(sqrt2329)", 4),
        ("N.critical_value_minimal_polynomial", 1),
        ("N.the_square_roots_in_the_witness_are_real", 4),
        ("N.witness_elements_are_spin-1", 3),
        ("N.|G9|^2=v_at_the_explicit_Hermitian_witness", 1),
        ("N.witness_frames_are_not_unbiased", 1),
        ("N.sup|G9|^2>=v>160/243_so_the_Q8_maximiser_is_not_a_G9_norm_maximiser", 1),)),
    ("unique_proof", (
        ("U.counterexample_without_degree_restriction", 1),
        ("U.counterexample_multidegree_(6,3,6)_exact_homogeneity", 3),
        ("U.counterexample_vanishes_on_quaternionic_triples", 4),
        ("U.step1_SU(3)-invariants_of_degree_0..3_are_1,Gram,det", 4),
        ("U.step2_rank_one_colour_matrices_span_the_Gram_terms", 9),
        ("U.step3_real_A_and_C_with_B=(0|e2,e4,e6)_quaternionic_det_M=1", 1),
        ("U.step4_reversal_of_e1_conjugates_M_and_A", 1),
        ("U.step5_divisibility_by_stv_diagonal_phases_preserve_det_M_and_a1a2a3", 1),
        ("U.step6_divisibility_by_Delta(C)_coincident_eigenvalues", 12),
        ("U.step7_degree_(3,3,3)_multiplier_space_is_const", 84),
        ("U.step8_degree_(4,3,3)_multiplier_space_is_tr(A)", 210))),
    ("unique_rank", (
        ("U.trace_polynomials_span_all_invariants_up_to_degree_(4,3,3)", 80),
        ("U.restriction_to_H3(H)_loses_exactly_one_dimension,_at_(3,3,3)", 80),)),
    ("free_jordan", (
        ("C.Jordan_formula_domain_is_the_whole_39-variable_slice", 39),
        ("C.Q8=2_Alt<(aob)o(b'oc),c'oa'>+(3/4)_Alt<a,b><b',c><c',a'>", 576),)),
    ("free_freudenthal", (
        ("C.Freudenthal_formula_domain_is_the_whole_39-variable_slice", 39),
        ("C.Q8=(1/8)_Alt_N(axb,b'xc,c'xa')+(1/2)_Alt<a,b><b',c><c',a'>", 576),)),
    ("free_generic", (
        ("C.both_formulas_on_dense_off-slice_triples_with_nonzero_traces", 5),
        ("C.the_two_invariants_are_independent", 1),
        ("C.on_H3(C)_T=-6D!=0,_so_Q8_is_the_only_s-identity_in_the_span", 1),
        ("C.[L_A,L_A^2]=0_so_A^A^2_has_no_52-component", 27),)),
    ("characters", (
        ("F.Weyl_group_order_1152", 1152),
        ("F.one_quadratic_and_one_cubic_invariant_on_26", 2),
        ("F.rho_is_half_the_sum_of_the_24_positive_roots", 24),
        ("F.Lambda^2(26)=52+273_as_characters", 3),
        ("F.26,_52_and_273_are_irreducible", 3),
        ("F.dim_Inv(S3xS3xS3)=77_and_dim_Inv(Lambda^3_S^3(26))=8", 3),
        ("F.dim_Inv(273^3)=2,_both_alternating", 3),)),
    ("inv_dims", (
        ("F.table_of_invariant_dimensions_up_to_degree_(4,3,3)", 30),)),
    ("norm_scale", (
        ("N.standard_scale_<G8_std,C>=3_Q8_and_|G8_std|^2=8/81_at_the_canonical_triple", 3),
        ("N.mccrimmon_scale_<G8_McCrimmon,C>=6_Q8_and_|G8_McCrimmon|^2=32/81_equals_2x_vector_4x_norm2", 3),
        ("N.canonical1_Q128=512_|G8_std|^2=72_<G8_std,C>=12=3_Q8_and_G8x128==grad128", 5),)),
)


def worker(n):
    global QUIET
    QUIET = True
    del RESULTS[:]                             # a late fork inherits the parent's list
    PARTS[n][1]()
    return RESULTS[:]


def main():
    global FAILFAST
    ap = argparse.ArgumentParser(prog="verify_j3o_g9_mubs.py",
                                 description="exact pure-stdlib certificate for the J3(O) MUB / G9 / Q8 study")
    ap.add_argument("--json", metavar="FILE", help="write the machine-readable report to FILE")
    ap.add_argument("--failfast", action="store_true", help="exit at the first failed check")
    ap.add_argument("--jobs", type=int, default=6, metavar="N", help="number of worker processes (default 6)")
    ap.add_argument("--only", action="append", metavar="PART", choices=[p for p, _ in PARTS],
                    help="run one part only (may not be repeated); the report is marked partial")
    args = ap.parse_args()                     # unknown flags or values: usage on stderr, exit code 2
    if args.only is not None and len(args.only) > 1:
        ap.error("repeated --only flags are not allowed")
    FAILFAST = args.failfast
    only = args.only[0] if args.only else None
    jobs = args.jobs
    if only is not None:
        dict(PARTS)[only]()
    elif jobs == 1:
        for _, part in PARTS:
            part()
    else:
        with multiprocessing.get_context("fork").Pool(jobs, maxtasksperchild=1) as pool:
            for res in pool.imap(worker, range(len(PARTS)), chunksize=1):
                for r in res:
                    RESULTS.append(r)
                    show(r)
    want = [e for p, cs in EXPECTED_CHECKS if only in (None, p) for e in cs]
    bad = manifest_problems([(r["check"], r["n"], r["pass"]) for r in RESULTS], want)
    if want == []:
        bad.append("empty table")
    for b in bad:
        print("FAIL MANIFEST " + b)
    print("MANIFEST %s: %d entries" % ("exact" if not bad else "VIOLATED", len(want)))
    partial = only is not None
    if args.json:
        with open(args.json, "w", encoding="utf-8") as fh:
            json.dump({"study": "J3(O): mutually unbiased Jordan frames, Glennie's identities, coordinate-free Q8",
                       "n_expected": len(want), "n_checks": len(RESULTS), "n_pass": sum(r["pass"] for r in RESULTS),
                       "manifest_exact": not bad, "all_pass": not bad and not partial,
                       "partial_run": partial, "full_certificate": not partial, "checks": RESULTS}, fh, indent=1)
            fh.write("\n")
    emit(0 if not bad else 1)


if __name__ == "__main__":
    main()
