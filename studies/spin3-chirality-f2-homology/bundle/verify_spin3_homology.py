"""Exact verifier for the Spin(3), chirality and F2 homology study.

Usage: verify_spin3_homology.py [--json | --facts | --emit]

  (no option)  run every check and print one line per check
  --json       run every check and print a machine readable summary
  --facts      print the ledger of verified facts used by the two documents
  --emit       print the certificate file recomputed from first principles

Only int and Fraction arithmetic is used.  There is no true division, no
floating point number and no assert statement in this file.

What is compared with the two documents, in this order:
  theorem_statements  theorem statements and selected formula lines must equal
                      templates whose numbers and formulas are computed here
  documents           every entry `key = value` must equal the computed fact
  reviewed_text       a digest per section; it detects any change of the
                      remaining prose, and it does not certify its content
The certificate is compared after canonical serialisation.  Identity of the raw
bytes is tested by run_r4.py.
"""
import hashlib
import json
import re
import sys
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
CERT_NAME = "spin3_chirality_homology_certificates.json"
DOC_NAMES = ("MANUSCRIPT.md", "STUDY_REPORT.md")
LMAX = 4
GEN_DEN = 210


class CheckFailure(Exception):
    """A mathematical condition was found to be false."""


FACTORIALS = [1]


def factorial(n):
    while len(FACTORIALS) <= n:
        FACTORIALS.append(FACTORIALS[-1] * len(FACTORIALS))
    return FACTORIALS[n]


def comb(n, k):
    return factorial(n) // (factorial(k) * factorial(n - k))


# ---------------------------------------------------------------- polynomials
SHIFT = 6
MASK = (1 << SHIFT) - 1


class P:
    """Sparse polynomial.  Keys are packed exponent vectors, 6 bits each."""
    __slots__ = ("d",)

    def __init__(self, d=None):
        self.d = {} if d is None else d

    @staticmethod
    def of(x):
        if isinstance(x, P):
            return x
        return P({0: x}) if x else P()

    def __add__(self, o):
        o = P.of(o)
        r = dict(self.d)
        for k, c in o.d.items():
            s = r.get(k, 0) + c
            if s:
                r[k] = s
            else:
                r.pop(k, None)
        return P(r)

    __radd__ = __add__

    def __neg__(self):
        return P({k: -c for k, c in self.d.items()})

    def __sub__(self, o):
        return self + (-P.of(o))

    def __rsub__(self, o):
        return P.of(o) + (-self)

    def __mul__(self, o):
        if not isinstance(o, P):
            return P({k: c * o for k, c in self.d.items()}) if o else P()
        r = {}
        for k, c in self.d.items():
            for m, e in o.d.items():
                n = k + m
                r[n] = r.get(n, 0) + c * e
        return P({k: c for k, c in r.items() if c})

    __rmul__ = __mul__

    def __pow__(self, n):
        r = P.of(1)
        for _ in range(n):
            r = r * self
        return r

    def __eq__(self, o):
        return self.d == P.of(o).d

    def __bool__(self):
        return bool(self.d)

    __hash__ = None


def var(i):
    return P({1 << (SHIFT * i): 1})


def expo(k, i):
    return (k >> (SHIFT * i)) & MASK


def exps(k, n):
    return tuple(expo(k, i) for i in range(n))


def pack(e):
    return sum(a << (SHIFT * i) for i, a in enumerate(e))


def diff(p, i):
    one = 1 << (SHIFT * i)
    return P({k - one: c * expo(k, i) for k, c in p.d.items() if expo(k, i)})


def degree_set(p, n):
    return {sum(exps(k, n)) for k in p.d}


def evalp(p, pt):
    pw = [[1] for _ in pt]
    total = 0
    for k, c in p.d.items():
        t = c
        for i, x in enumerate(pt):
            e = expo(k, i)
            while len(pw[i]) <= e:
                pw[i].append(pw[i][-1] * x)
            if e:
                t = t * pw[i][e]
        total += t
    return total


def evalmat(m, pt):
    """Evaluate a matrix of polynomials, sharing the monomial values."""
    val = {}
    out = []
    for row in m:
        line = []
        for p in row:
            t = 0
            for k, c in p.d.items():
                v = val.get(k)
                if v is None:
                    v = 1
                    for i, x in enumerate(pt):
                        v = v * x ** expo(k, i)
                    val[k] = v
                t += c * v
            line.append(t)
        out.append(line)
    return out


def psum(items):
    r = {}
    for p in items:
        for k, c in p.d.items():
            r[k] = r.get(k, 0) + c
    return P({k: c for k, c in r.items() if c})


class Z:
    """Gaussian number re + i im over int, Fraction or P."""
    __slots__ = ("re", "im")

    def __init__(self, re, im=0):
        self.re = re
        self.im = im

    def __add__(self, o):
        if not isinstance(o, Z):
            o = Z(o)
        return Z(self.re + o.re, self.im + o.im)

    __radd__ = __add__

    def __mul__(self, o):
        if not isinstance(o, Z):
            return Z(self.re * o, self.im * o)
        return Z(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    __rmul__ = __mul__

    def conj(self):
        return Z(self.re, -self.im)

    def __bool__(self):
        return bool(self.re) or bool(self.im)


def ipow(k):
    """The Gaussian unit i^k."""
    return (Z(1), Z(0, 1), Z(-1), Z(0, -1))[k % 4]


# ------------------------------------------------------------ linear algebra
def matmul(a, b):
    cols = list(zip(*b))
    return [[sum(x * y for x, y in zip(r, c) if x and y) for c in cols] for r in a]


def transpose(a):
    return [list(r) for r in zip(*a)]


def identity(n, c=1):
    return [[c if i == j else 0 for j in range(n)] for i in range(n)]


def scale(a, c):
    return [[x * c for x in r] for r in a]


def polymatmul(a, b):
    cols = list(zip(*b))
    return [[psum([x * y for x, y in zip(r, c) if x and y]) for c in cols] for r in a]


def det3(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def squarefree(n):
    """Squarefree part of a positive integer."""
    s, p = 1, 2
    while p * p <= n:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e & 1:
            s *= p
        p += 1
    return s * n


def square_class(x):
    x = Fraction(x)
    return squarefree(x.numerator * x.denominator)


def is_gaussian_norm_class(n):
    """True when the squarefree integer n is a sum of two rational squares."""
    p = 2
    while p * p <= n:
        if n % p == 0:
            if p % 4 == 3:
                return False
            n //= p
        else:
            p += 1
    return n % 4 != 3


def is_square(n):
    return n >= 0 and isqrt(n) ** 2 == n


# ---------------------------------------------------- rotations and harmonics
def rotation(q):
    """Homogeneous Euler-Rodrigues matrix; for |q| = 1 it is the rotation."""
    w, x, y, z = q
    return [[w * w + x * x - y * y - z * z, 2 * (x * y - w * z), 2 * (x * z + w * y)],
            [2 * (x * y + w * z), w * w - x * x + y * y - z * z, 2 * (y * z - w * x)],
            [2 * (x * z - w * y), 2 * (y * z + w * x), w * w - x * x - y * y + z * z]]


def qmul(p, q):
    a, b, c, d = p
    e, f, g, h = q
    return (a * e - b * f - c * g - d * h, a * f + b * e + c * h - d * g,
            a * g - b * h + c * e + d * f, a * h + b * g - c * f + d * e)


def qnorm2(q):
    return sum(t * t for t in q)


def monomials(l):
    return [(a, b, l - a - b) for a in range(l, -1, -1) for b in range(l - a, -1, -1)]


def fischer(f, g, mons):
    """Fischer product of two coefficient vectors on the given monomials."""
    return sum(x * y * factorial(m[0]) * factorial(m[1]) * factorial(m[2])
               for x, y, m in zip(f, g, mons) if x and y)


def laplacian3(vec, mons):
    r = {}
    for c, m in zip(vec, mons):
        for i in range(3):
            if c and m[i] >= 2:
                k = tuple(m[j] - 2 * (j == i) for j in range(3))
                r[k] = r.get(k, 0) + c * m[i] * (m[i] - 1)
    return {k: c for k, c in r.items() if c}


def weight_harmonic(l, m):
    """Primitive integer coefficients of (x+iy)^m P(z, x^2+y^2): (re, im)."""
    cs = [Fraction(1)]
    k = 0
    while l - m - 2 * k >= 2:
        j = l - m - 2 * k
        cs.append(-cs[-1] * j * (j - 1) * Fraction(1, 4 * (k + 1) * (k + 1 + m)))
        k += 1
    x, y, z = var(0), var(1), var(2)
    lead = Z(P.of(1), P())
    for _ in range(m):
        lead = lead * Z(x, y)
    tail = psum([z ** (l - m - 2 * k) * (x * x + y * y) ** k * c for k, c in enumerate(cs)])
    out = []
    for part in (lead.re * tail, lead.im * tail):
        out.append([part.d.get(pack(e), Fraction(0)) for e in monomials(l)])
    den = 1
    for c in out[0] + out[1]:
        den = den * c.denominator // gcd(den, c.denominator)
    ints = [[int(c * den) for c in v] for v in out]
    g = gcd(*(ints[0] + ints[1]))
    return [[c // g for c in v] for v in ints]


def pair_isometry(nm, nn, n0):
    """Integers (a1, a2, b1, b2) and a rational r with
    ((a1^2 + a2^2) nm + (b1^2 + b2^2) nn) r^2 = n0."""
    for a1, a2, b1, b2 in product(range(8), repeat=4):
        v = (a1 * a1 + a2 * a2) * nm + (b1 * b1 + b2 * b2) * nn
        if a1 >= a2 and b1 >= b2 and v:
            x = Fraction(n0, v)
            if is_square(x.numerator) and is_square(x.denominator):
                return a1, a2, b1, b2, Fraction(isqrt(x.numerator), isqrt(x.denominator))
    raise CheckFailure("no isometry found in the search box")


PAIRING = {1: [(1,)], 2: [(1, 2)], 3: [(1, 2), (3,)], 4: [(1,), (2,), (3, 4)]}


def orthonormal_basis(l):
    """Rational harmonic basis with one common Fischer norm: (den, rows)."""
    mons = monomials(l)
    h0 = weight_harmonic(l, 0)[0]
    n0 = fischer(h0, h0, mons)
    rows = [[Fraction(c) for c in h0]]

    def add(al, be, hm, hn):
        z = [Z(a, b) * al + Z(c, d) * be for a, b, c, d in zip(hm[0], hm[1], hn[0], hn[1])]
        rows.append([t.re for t in z])
        rows.append([t.im for t in z])

    zero = [[0] * len(mons)] * 2
    for block in PAIRING.get(l, []):
        hm = weight_harmonic(l, block[0])
        nm = fischer(hm[0], hm[0], mons)
        hn = weight_harmonic(l, block[1]) if len(block) == 2 else zero
        nn = fischer(hn[0], hn[0], mons)
        a1, a2, b1, b2, r = pair_isometry(nm, nn, n0)
        al, be = Z(a1 * r, a2 * r), Z(b1 * r, b2 * r)
        add(al, be, hm, hn)
        if len(block) == 2:
            # Gaussian scalar sigma with |sigma|^2 = 1/(nm nn)
            u, v = next((i, j) for i in range(1, 12) for j in range(i + 1)
                        if is_square((i * i + j * j) * nm * nn))
            inv = Fraction(1, isqrt((u * u + v * v) * nm * nn))
            sg = Z(u * inv, v * inv)
            add(sg * be.conj() * -nn, sg * al.conj() * nm, hm, hn)
    den = 1
    for r in rows:
        for c in r:
            den = den * c.denominator // gcd(den, c.denominator)
    ints = [[int(c * den) for c in r] for r in rows]
    g = gcd(den, *[c for r in ints for c in r])
    return den // g, [[c // g for c in r] for r in ints]


def integral_basis(l):
    """Z-basis K (columns) of integer harmonics and an integer left inverse L."""
    mons = monomials(l)
    n = len(mons)
    low = monomials(l - 2) if l >= 2 else []
    a = [[0] * n for _ in low]
    for j in range(n):
        for k, c in laplacian3([int(i == j) for i in range(n)], mons).items():
            a[low.index(k)][j] = c
    u, v = identity(n), identity(n)
    piv = 0
    for r in range(len(low)):
        while True:
            nz = [j for j in range(piv, n) if a[r][j]]
            if len(nz) <= 1:
                break
            p = min(nz, key=lambda j: (abs(a[r][j]), j))
            for j in nz:
                if j != p:
                    q = a[r][j] // a[r][p]
                    for m in (a, u):
                        for row in m:
                            row[j] -= q * row[p]
                    v[p] = [s + q * t for s, t in zip(v[p], v[j])]
        if nz:
            p = nz[0]
            for m in (a, u):
                for row in m:
                    row[p], row[piv] = row[piv], row[p]
            v[p], v[piv] = v[piv], v[p]
            piv += 1
    return [row[piv:] for row in u], v[piv:]


def sym_power(m, l):
    """Matrix of f -> f(m X) on degree l monomials, keyed [(beta, alpha)]."""
    cur = {(0, 0, 0): {(0, 0, 0): P.of(1)}}
    for _ in range(l):
        nxt = {}
        for al, img in cur.items():
            for i in range(3):
                be = tuple(al[j] + (j == i) for j in range(3))
                if be in nxt:
                    continue
                r = {}
                for k, c in img.items():
                    for j in range(3):
                        if m[i][j]:
                            kk = tuple(k[t] + (t == j) for t in range(3))
                            r[kk] = r[kk] + c * m[i][j] if kk in r else c * m[i][j]
                nxt[be] = r
        cur = nxt
    return cur


# -------------------------------------------------------------- binary forms
def fmul(a, b):
    r = [Z(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    r[i + j] = r[i + j] + x * y
    return r


def fpow(a, n):
    r = [Z(1)]
    for _ in range(n):
        r = fmul(r, a)
    return r


NULLV = ([Z(1), Z(0), Z(-1)], [Z(0, 1), Z(0), Z(0, 1)], [Z(0), Z(-2), Z(0)])


def pullback(vec, l):
    """Restrict a degree l polynomial to the null cone parametrisation n(u,v)."""
    out = [Z(0)] * (2 * l + 1)
    for c, m in zip(vec, monomials(l)):
        if c:
            f = [Z(c)]
            for i in range(3):
                f = fmul(f, fpow(NULLV[i], m[i]))
            out = [a + b for a, b in zip(out, f)]
    return out


def falling(n, k):
    r = 1
    for i in range(k):
        r *= n - i
    return r


TV = {}


def tcoef(n1, a, n2, b, k):
    key = (n1, a, n2, b, k)
    if key not in TV:
        TV[key] = sum((-1) ** i * comb(k, i) * falling(n1 - a, k - i) * falling(a, i)
                      * falling(n2 - b, i) * falling(b, k - i) for i in range(k + 1))
    return TV[key]


def transvectant(f, g, k):
    n1, n2 = len(f) - 1, len(g) - 1
    out = [Z(0)] * (n1 + n2 - 2 * k + 1)
    for a, x in enumerate(f):
        if x:
            for b, y in enumerate(g):
                if y and 0 <= a + b - k < len(out):
                    t = tcoef(n1, a, n2, b, k)
                    if t:
                        out[a + b - k] = out[a + b - k] + x * y * t
    return out


def triple(f, g, h):
    """Contract three forms of degree 2l1, 2l2, 2l3; returns (value, defect).

    The value is real for even l1+l2+l3 and purely imaginary for odd; the
    corresponding real number is returned together with the other part."""
    l1, l2, l3 = (len(t) // 2 for t in (f, g, h))
    v = transvectant(transvectant(f, g, l1 + l2 - l3), h, 2 * l3)[0]
    return (v.im, v.re) if (l1 + l2 + l3) & 1 else (v.re, v.im)


def linear_form(x):
    """The quadratic binary form x . n(u,v)."""
    return [Z(x[0], x[1]), Z(-2 * x[2]), Z(-x[0], x[1])]


def multipole(cloud, l, a=0):
    """M_{a,l} = sum_i |x_i|^{2a} (x_i . n)^l."""
    out = [Z(0)] * (2 * l + 1)
    for x in cloud:
        w = 1
        for _ in range(a):
            w = w * dot(x, x)
        out = [s + t * w for s, t in zip(out, fpow(linear_form(x), l))]
    return out


def is_zero_form(f):
    return not any(f)


# --------------------------------------------------------- F2 linear algebra
def parity(x):
    return x.bit_count() & 1


def rref(rows):
    """Reduced echelon form over F2: list of (pivot bit, vector, combination)."""
    basis = []
    for i, v in enumerate(rows):
        c = 1 << i
        for p, b, bc in basis:
            if v & p:
                v ^= b
                c ^= bc
        if v:
            p = v & -v
            basis = [(q, b ^ v, bc ^ c) if b & p else (q, b, bc) for q, b, bc in basis]
            basis.append((p, v, c))
    return basis


def reduce_vec(basis, v):
    c = 0
    for p, b, bc in basis:
        if v & p:
            v ^= b
            c ^= bc
    return v, c


def rank2(rows):
    return len(rref(rows))


def kernel2(rows, n):
    """Basis of {v : <row, v> = 0 for all rows}."""
    basis = rref(rows)
    piv = {p for p, _, _ in basis}
    out = []
    for j in range(n):
        if not (1 << j) & sum(piv):
            v = 1 << j
            for p, b, _ in basis:
                if b >> j & 1:
                    v |= p
            out.append(v)
    return out


def syndrome(rows, e):
    return sum(parity(r & e) << i for i, r in enumerate(rows))


def combine(rows, c):
    v = 0
    for i, r in enumerate(rows):
        if c >> i & 1:
            v ^= r
    return v


def span(rows):
    out = [0]
    for r in rows:
        out += [v ^ r for v in out]
    return out


def logical_basis(hx, hz, n):
    """Canonical (LX, LZ): LX in ker HZ, LZ in ker HX, LX LZ^T = I."""
    def complement(stab, ker):
        cur = rref(stab)
        out = []
        for v in ker:
            r, _ = reduce_vec(cur, v)
            if r:
                out.append(r)
                cur = rref(stab + out)
        return out
    lx = complement(hx, kernel2(hz, n))
    lz = complement(hz, kernel2(hx, n))
    k = len(lx)
    gram = [sum(parity(lx[i] & lz[j]) << j for j in range(k)) for i in range(k)]
    # new LZ rows: invert the transpose of the pairing matrix
    cols = [sum((gram[i] >> j & 1) << i for i in range(k)) for j in range(k)]
    basis = rref(cols)
    new = [0] * k
    for p, _, c in basis:
        new[p.bit_length() - 1] = combine(lz, c)
    return lx, new


def surface_code(d):
    """Rotated planar surface code on a d x d grid of qubits."""
    hx, hz = [], []
    for r in range(-1, d):
        for c in range(-1, d):
            cells = [(r + i, c + j) for i in (0, 1) for j in (0, 1)
                     if 0 <= r + i < d and 0 <= c + j < d]
            is_x = (r + c) % 2 == 0
            if len(cells) == 4 or (len(cells) == 2 and
                                   ((r in (-1, d - 1)) if is_x else (c in (-1, d - 1)))):
                (hx if is_x else hz).append(sum(1 << (i * d + j) for i, j in cells))
    return d * d, hx, hz


def toric_code(s):
    """Toric code on an s x s torus, a control with k = 2."""
    def h(r, c):
        return 1 << (2 * ((r % s) * s + c % s))

    def v(r, c):
        return 1 << (2 * ((r % s) * s + c % s) + 1)
    star = [h(r, c) | h(r, c - 1) | v(r, c) | v(r - 1, c) for r in range(s) for c in range(s)]
    plaq = [h(r, c) | h(r + 1, c) | v(r, c) | v(r, c + 1) for r in range(s) for c in range(s)]
    return 2 * s * s, star, plaq


def color_lattice(d):
    """Triangular 6.6.6 colour code: (n, faces, colours)."""
    top = 3 * (d - 1) // 2
    qubits, centers = {}, []
    for r in range(top + 1):
        for c in range(r + 1):
            if (r + c) % 3 == 1:
                centers.append((r, c))
            else:
                qubits[(r, c)] = len(qubits)
    faces = []
    for r, c in centers:
        nb = [(r, c - 1), (r, c + 1), (r - 1, c), (r + 1, c), (r + 1, c + 1), (r - 1, c - 1)]
        faces.append(sum(1 << qubits[p] for p in nb if p in qubits))
    return len(qubits), faces, [r % 3 for r, _ in centers]


def codes():
    out = {}
    for d in (3, 5, 7):
        out["surface_d%d" % d] = surface_code(d)
    for d in (3, 5, 7):
        n, faces, _ = color_lattice(d)
        out["color_d%d" % d] = (n, faces, list(faces))
    out["toric_3"] = toric_code(3)
    return out


DIST = {"surface_d3": 3, "surface_d5": 5, "surface_d7": 7, "color_d3": 3, "color_d5": 5,
        "color_d7": 7, "toric_3": 3}


def dual_disc(d):
    """Dual triangulated disc of the triangular colour code.

    Every qubit is a triangle with one vertex of each colour; a missing colour
    is supplied by the boundary vertex of that colour, numbered F, F+1, F+2.
    Returns (n, faces, colours, triangles, edges) with edges[c] the edges that
    avoid colour c, as a dict (vertex, vertex) -> list of triangles."""
    n, faces, colours = color_lattice(d)
    nf = len(faces)
    tri = []
    for q in range(n):
        t = [nf, nf + 1, nf + 2]
        seen = set()
        for f in range(nf):
            if faces[f] >> q & 1:
                if colours[f] in seen:
                    raise CheckFailure("two faces of one colour meet at a qubit")
                seen.add(colours[f])
                t[colours[f]] = f
        tri.append(tuple(t))
    edges = [{}, {}, {}]
    for q, t in enumerate(tri):
        for c in range(3):
            a, b = [t[e] for e in range(3) if e != c]
            edges[c].setdefault((a, b), []).append(q)
    return n, faces, colours, tri, edges


def restriction(d, c):
    """Restriction chain map deleting colour c.

    Returns (edge list, pi1 columns per qubit, d1 rows, d2 rows, face ids of
    the kept colours, face ids of colour c)."""
    n, faces, colours, tri, edges = dual_disc(d)
    keys = sorted(edges[c])
    index = {k: i for i, k in enumerate(keys)}
    pi1 = []
    for q in range(n):
        a, b = [tri[q][e] for e in range(3) if e != c]
        pi1.append(1 << index[(a, b)])
    keep = [f for f in range(len(faces)) if colours[f] != c]
    drop = [f for f in range(len(faces)) if colours[f] == c]
    d1 = [sum(1 << i for i, k in enumerate(keys) if f in k) for f in keep]
    d2 = []
    for f in drop:
        v = 0
        for q in range(n):
            if tri[q][c] == f:
                v ^= pi1[q]
        d2.append(v)
    return keys, pi1, d1, d2, keep, drop


def push(cols, e):
    """Image of the chain e under the map with the given columns."""
    v = 0
    while e:
        low = e & -e
        v ^= cols[low.bit_length() - 1]
        e ^= low
    return v


# ------------------------------------------------------------------ templates
def d2_orbit(a, b, c):
    return [(a, b, c), (a, -b, -c), (-a, b, -c), (-a, -b, c)]


def t_orbit(a, b, c):
    return [p for x in ((a, b, c), (b, c, a), (c, a, b)) for p in d2_orbit(*x)]


def templates():
    return {
        "T1_generic_tetrahedron": [(1, 0, 0), (0, 2, 0), (0, 0, 3), (-1, -2, -3)],
        "T2_peroxide_C2": [(1, 0, -1), (-1, 0, -1), (1, 2, 1), (-1, -2, 1)],
        "T3_six_atom_D2": d2_orbit(1, 2, 3) + [(2, 0, 0), (-2, 0, 0)],
        "T4_disphenoid_D2": d2_orbit(1, 2, 3),
        "T5_twelve_atom_T": t_orbit(1, 2, 3),
        "C1_regular_tetrahedron": d2_orbit(1, 1, 1),
        "C2_mirror_disphenoid": d2_orbit(1, 1, 3),
    }


def neg(cloud):
    return [tuple(-t for t in x) for x in cloud]


ODD_TRIPLES = [t for t in product(range(1, 7), repeat=3)
               if t[0] <= t[1] <= t[2] <= t[0] + t[1] and sum(t) & 1 and sum(t) <= 13]
EVEN_TRIPLES = [t for t in product(range(1, 5), repeat=3)
                if t[0] <= t[1] <= t[2] <= t[0] + t[1] and not sum(t) & 1]

# template -> (first odd triple that survives, radial channels used)
LADDER = {
    "T1_generic_tetrahedron": ((1, 1, 1), (1, 2, 3)),
    "T2_peroxide_C2": ((1, 2, 2), (1, 0, 1)),
    "T3_six_atom_D2": ((2, 2, 3), (0, 1, 0)),
    "T4_disphenoid_D2": ((2, 3, 4), (0, 0, 0)),
    "T5_twelve_atom_T": ((3, 4, 6), (0, 0, 0)),
}

UNIT_Q = [((1, 1, 1, 1), 2), ((3, 4, 0, 0), 5), ((1, 2, 2, 4), 5), ((2, 3, 6, 0), 7),
          ((4, 4, 7, 0), 9), ((2, 4, 5, 6), 9), ((1, 3, 3, 9), 10)]
HURWITZ2 = ([tuple(s * 2 * (i == j) for i in range(4)) for j in range(4) for s in (1, -1)]
            + list(product((1, -1), repeat=4)))


def rotate(cloud, q, n):
    r = rotation(q)
    d = Fraction(1, n * n)
    return [tuple(dot(row, x) * d for row in r) for x in cloud]


def odd_vanishes(cloud, t, channels=4):
    """True if every contraction of type t over the radial channels is zero."""
    ms = [[multipole(cloud, l, a) for a in range(channels)] for l in t]
    for f in ms[0]:
        for g in ms[1]:
            for h in ms[2]:
                if any(triple(f, g, h)):
                    return False
    return True


def isometries(cloud):
    """Number of (proper, improper) isometries about the origin permuting the cloud."""
    n = len(cloud)
    g = [[dot(a, b) for b in cloud] for a in cloud]
    base = next(t for t in combinations(range(n), 3) if det3(*[cloud[i] for i in t]))
    d0 = det3(*[cloud[i] for i in base])
    count = {1: 0, -1: 0}

    def extend(img):
        k = len(img)
        if k == n:
            s = det3(*[cloud[img[i]] for i in base])
            count[1 if s == d0 else -1] += 1
            return
        for j in range(n):
            if j not in img and g[k][k] == g[j][j] and all(g[k][i] == g[j][img[i]]
                                                           for i in range(k)):
                extend(img + [j])
    extend([])
    return count[1], count[-1]


# ------------------------------------------------------------------- context
class Context:
    """Holds the certificate, the documents, memoised objects and the facts.

    Certificate reads are tracked through the memo table, so that for every
    check the exact set of certificate sections it depends on is known."""

    def __init__(self, cert, docs, facts=None):
        self.cert = cert
        self.docs = docs
        self.facts = dict(facts or {})
        self.memo = {}
        self.frames = [set()]
        self.cases = 0

    def need(self, cond, msg):
        self.cases += 1
        if not cond:
            raise CheckFailure(msg)

    def sec(self, name):
        self.frames[-1].add(name)
        return self.cert[name]

    def get(self, key, fn):
        if key not in self.memo:
            self.frames.append(set())
            value = fn()
            self.memo[key] = (value, self.frames.pop())
        value, deps = self.memo[key]
        self.frames[-1] |= deps
        return value

    def fact(self, name, value):
        self.facts[name] = str(value)

    # ---- derived objects
    def basis(self, l):
        """Certified orthonormal rational basis, as integer rows over den."""
        return self.get(("basis", l), lambda: (
            self.sec("p1_harmonics")[str(l)]["den"], self.sec("p1_harmonics")[str(l)]["rows"]))

    def forms(self, l):
        """Pullbacks of the certified basis (integer scaled), with the norm."""
        def make():
            _, rows = self.basis(l)
            fs = [pullback(r, l) for r in rows]
            w = [factorial(2 * l - k) * factorial(k) for k in range(2 * l + 1)]
            kap = sum((t * t.conj()).re * w[k] for k, t in enumerate(fs[0]))
            return fs, w, kap
        return self.get(("forms", l), make)

    def dmat(self, l):
        """Numerators of the orthonormal D^l(q) from Sym^{2l}; (den, matrix)."""
        def make():
            fs, w, kap = self.forms(l)
            qw, qx, qy, qz = (var(i) for i in range(4))
            new_u, new_v = [Z(qw, qz), Z(qy, qx)], [Z(-qy, qx), Z(qw, -qz)]
            n = 2 * l
            images = [fmul(fpow(new_u, n - k), fpow(new_v, k)) for k in range(n + 1)]
            cols = []
            for f in fs:
                img = [Z(P(), P()) for _ in range(n + 1)]
                for k, t in enumerate(f):
                    if t:
                        img = [a + b * t for a, b in zip(img, images[k])]
                col = []
                for g in fs:
                    s = Z(P(), P())
                    for k in range(n + 1):
                        if g[k]:
                            s = s + img[k] * (g[k].conj() * w[k])
                    if P.of(s.im):
                        raise CheckFailure("matrix entry is not real")
                    col.append(P.of(s.re))
                cols.append(col)
            g = kap
            for c in cols:
                for p in c:
                    g = gcd(g, *p.d.values())
            mat = transpose([[P({k: v // g for k, v in p.d.items()}) for p in c] for c in cols])
            return kap // g, mat
        return self.get(("dmat", l), make)

    def dval(self, l, q):
        """Numerator matrix of D^l at an integer point (denominator den)."""
        return self.get(("dval", l, q), lambda: evalmat(self.dmat(l)[1], q))

    def dint(self, l):
        """Integral form L Sym^l(R^T) K computed from the certified K, L."""
        def make():
            s = self.sec("p1_integral")[str(l)]
            kk, ll = s["K"], s["L"]
            mons = monomials(l)
            q = tuple(var(i) for i in range(4))
            sp = sym_power(transpose(rotation(q)), l)
            m = [[sp[al].get(be, P()) for al in mons] for be in mons]
            return polymatmul(polymatmul(ll, m), kk)
        return self.get(("dint", l), make)

    def generators(self, l):
        """Matrices of -(e_a x X).grad on the certified orthonormal basis."""
        def make():
            _, rows = self.basis(l)
            mons = monomials(l)
            idx = {m: i for i, m in enumerate(mons)}
            n0 = fischer(rows[0], rows[0], mons)
            out = []
            for a in range(3):
                b, c = (a + 1) % 3, (a + 2) % 3
                cols = []
                for r in rows:
                    im = [0] * len(mons)
                    for co, m in zip(r, mons):
                        # (e_a x X)_b = -X_c and (e_a x X)_c = X_b
                        for s, i, j in ((1, b, c), (-1, c, b)):
                            if co and m[i]:
                                k = list(m)
                                k[i] -= 1
                                k[j] += 1
                                im[idx[tuple(k)]] += s * co * m[i]
                    cols.append([Fraction(fischer(t, im, mons), n0) for t in rows])
                out.append(transpose(cols))
            return out
        return self.get(("gen", l), make)

    def igenerators(self, l):
        """Generators times GEN_DEN, as integer matrices."""
        def make():
            out = [scale(m, GEN_DEN) for m in self.generators(l)]
            if any(Fraction(t).denominator != 1 for m in out for r in m for t in r):
                raise CheckFailure("GEN_DEN does not clear the generators")
            return [[[int(t) for t in r] for r in m] for m in out]
        return self.get(("igen", l), make)

    def code(self, name):
        def make():
            s = self.sec("p3_codes")[name]
            return s["n"], s["HX"], s["HZ"], s["LX"], s["LZ"]
        return self.get(("code", name), make)


def rejects(fn, *args):
    """True if fn(*args) reports a false condition; used to test the guards."""
    try:
        fn(*args)
    except CheckFailure:
        return True
    return False


def linear_text(values, name):
    """The formula a*name+b through all pairs (argument, value), as text."""
    xs = sorted(values)
    slope = Fraction(values[xs[1]] - values[xs[0]], xs[1] - xs[0])
    const = values[xs[0]] - slope * xs[0]
    if len(xs) < 3 or any(slope * x + const != values[x] for x in xs):
        raise CheckFailure("the values %s are not linear in %s" % (values, name))
    den = slope.denominator * const.denominator // gcd(slope.denominator, const.denominator)
    a, b = int(slope * den), int(const * den)
    text = ("" if a == 1 else str(a)) + name + ("%+d" % b if b else "")
    return text if den == 1 else "(%s)/%d" % (text, den)


def log2_exact(x):
    """Exponent of a power of two."""
    x = Fraction(x)
    n = x.numerator
    if x.denominator != 1 or n < 1 or n & (n - 1):
        raise CheckFailure("not a power of two")
    return n.bit_length() - 1


def fmt(x):
    x = Fraction(x)
    return str(x.numerator) if x.denominator == 1 else "%d/%d" % (x.numerator, x.denominator)


def tri_name(t):
    return "".join(str(i) for i in t)


# ============================================================ Pillar 1 checks
def chk_p1_harmonic_basis(c):
    for l in range(LMAX + 1):
        den, rows = c.basis(l)
        mons = monomials(l)
        c.need(len(rows) == 2 * l + 1 and den > 0, "basis size for l=%d" % l)
        n0 = fischer(rows[0], rows[0], mons)
        for i, r in enumerate(rows):
            c.need(len(r) == len(mons) and not laplacian3(r, mons), "not harmonic l=%d" % l)
            for j in range(i + 1):
                c.need(fischer(r, rows[j], mons) == (n0 if i == j else 0),
                       "Fischer Gram matrix is not scalar for l=%d" % l)
        h0 = weight_harmonic(l, 0)[0]
        c.need(n0 == den * den * fischer(h0, h0, mons), "common norm for l=%d" % l)
        c.fact("P1.basis_norm.l%d" % l, fmt(Fraction(n0, den * den)))


def chk_p1_square_class(c):
    for l in range(1, 41):
        prod = 2 ** l
        for m in range(1, l + 1):
            prod *= factorial(l + m) * factorial(l - m)
        root = 2 ** l
        for k in range(1, l + 1):
            root *= factorial(2 * k - 1)
        c.need(prod == root * root, "square product identity at l=%d" % l)
    for l in range(1, 9):
        mons = monomials(l)
        h0 = weight_harmonic(l, 0)[0]
        n0 = fischer(h0, h0, mons)
        total = Fraction(1)
        for m in range(1, l + 1):
            hr, hi = weight_harmonic(l, m)
            nm = fischer(hr, hr, mons)
            c.need(nm == fischer(hi, hi, mons) and fischer(hr, hi, mons) == 0, "weight pair")
            ratio = Fraction(nm, n0)
            c.need(square_class(ratio) == squarefree(2 * factorial(l + m) * factorial(l - m)),
                   "square class of the weight norm l=%d m=%d" % (l, m))
            total *= ratio
        c.need(square_class(total) == 1, "determinant class l=%d" % l)
    for l in range(1, LMAX + 1):
        cl = [squarefree(2 * factorial(l + m) * factorial(l - m)) for m in range(1, l + 1)]
        c.fact("P1.weight_classes.l%d" % l, ",".join(map(str, cl)))
        for block in PAIRING[l]:
            q = 1
            for m in block:
                q *= cl[m - 1]
            c.need(is_gaussian_norm_class(squarefree(q)), "pairing block is not a norm")
        if l in (2, 3):
            c.need(any(not is_gaussian_norm_class(t) for t in cl),
                   "weight basis alone would already be rational")
    squares = {i * i for i in range(20)}
    for n in range(1, 301):
        if squarefree(n) == n:
            c.need(is_gaussian_norm_class(n) == any(n - t in squares for t in squares),
                   "norm test against enumeration at %d" % n)


def chk_p1_integral_form(c):
    for l in range(LMAX + 1):
        s = c.sec("p1_integral")[str(l)]
        mons = monomials(l)
        kk, ll = s["K"], s["L"]
        c.need(all(type(t) is int for r in kk + ll for t in r), "integrality")
        c.need(len(kk) == len(mons) and len(kk[0]) == 2 * l + 1, "shape of K")
        c.need(matmul(ll, kk) == identity(2 * l + 1), "L is not a left inverse of K, l=%d" % l)
        for col in transpose(kk):
            c.need(not laplacian3(col, mons), "column of K is not harmonic, l=%d" % l)
        c.need((l + 1) * (l + 2) // 2 - l * (l - 1) // 2 == 2 * l + 1, "dimension count")


def poly_list(p):
    return [list(exps(k, 4)) + [v] for k, v in sorted(p.d.items())]


def chk_p1_polynomial_lift(c):
    terms, degree = 0, {}
    for l in range(LMAX + 1):
        dint = c.dint(l)
        den, dm = c.dmat(l)
        bden, rows = c.basis(l)
        table = c.sec("p1_integral_D")[str(l)]
        for i in range(2 * l + 1):
            for j in range(2 * l + 1):
                p = dint[i][j]
                c.need(all(type(v) is int for v in p.d.values()), "coefficient not an integer")
                c.need(degree_set(p, 4) <= {2 * l}, "entry not homogeneous of degree 2l")
                c.need(table[i][j] == poly_list(p), "stored polynomial l=%d (%d,%d)" % (l, i, j))
                c.need(degree_set(dm[i][j], 4) <= {2 * l}, "Sym entry degree")
                terms += len(p.d) if l == LMAX else 0
        degree[l] = max(max(degree_set(p, 4)) for r in dint for p in r if p)
        # change of basis T = L O between integral and orthonormal bases
        t = matmul(c.sec("p1_integral")[str(l)]["L"], transpose(rows))
        c.need(matmul(c.sec("p1_integral")[str(l)]["K"], t) == transpose(rows), "basis change")
        c.need(polymatmul(scale(dint, den), t) == polymatmul(t, dm),
               "Sym^{2l} and harmonic constructions disagree, l=%d" % l)
        c.fact("P1.orthonormal_den.l%d" % l, den)
        e = evalmat(dm, (1, 0, 0, 0))
        c.need(e == identity(2 * l + 1, den), "D(1) is not the identity")
    c.need(c.dmat(1)[0] == 1, "l=1 denominator")
    c.fact("P1.integral_terms.l4", terms)
    c.fact("P1.degree_formula", linear_text(degree, "l"))


def norm_poly():
    return psum([var(i) * var(i) for i in range(4)])


def chk_p1_orthogonality(c):
    exponent = {}
    for l in range(LMAX + 1):
        den, dm = c.dmat(l)
        target = norm_poly() ** (2 * l) * (den * den)
        tr = transpose(dm)
        for i in range(2 * l + 1):
            for j in range(i + 1):
                s = psum([a * b for a, b in zip(tr[i], tr[j])])
                c.need(s == (target if i == j else 0),
                       "D^T D = |q|^{4l} I fails for l=%d at (%d,%d)" % (l, i, j))
        s = psum([a * a for a in tr[0]])
        exponent[l] = log2_exact(Fraction(evalp(s, (2, 0, 0, 0)), evalp(s, (1, 0, 0, 0))))
    c.fact("P1.gram_exponent", linear_text(exponent, "l"))


def chk_p1_homomorphism(c):
    p = tuple(var(i) for i in range(4))
    q = tuple(var(i + 4) for i in range(4))
    c.need(polymatmul(rotation(p), rotation(q)) == rotation(qmul(p, q)),
           "R(pq) = R(p)R(q) as polynomials in eight variables")
    d, m1 = c.dmat(1)
    pts = HURWITZ2 + [u for u, _ in UNIT_Q] + [(1, -2, 3, 5), (0, 1, -1, 7)]
    for l in range(LMAX + 1):
        den, _ = c.dmat(l)
        for a in pts[::3]:
            for b in pts:
                ab = qmul(a, b)
                c.need(matmul(c.dval(l, a), c.dval(l, b)) == scale(c.dval(l, ab), den),
                       "homomorphism l=%d at %s %s" % (l, a, b))
        # literal unit quaternions
        for (a, n) in UNIT_Q:
            c.need(qnorm2(a) == n * n, "not a rational point of the sphere")
            f = den * n ** (2 * l)
            m = c.dval(l, a)
            c.need(matmul(transpose(m), m) == identity(2 * l + 1, f * f), "orthogonal matrix")
            c.need(c.dval(l, tuple(-t for t in a)) == c.dval(l, a), "even in q")
    c.fact("P1.hurwitz_units", len(set(HURWITZ2)))


def chk_p1_degree_sharp(c):
    for l in range(LMAX + 1):
        for r in c.dmat(l)[1]:
            for p in r:
                lap = psum([diff(diff(p, i), i) for i in range(4)])
                c.need(not lap, "entry is not harmonic on R^4, l=%d" % l)
        c.need(any(p for r in c.dmat(l)[1] for p in r), "zero matrix")


def chk_p1_jacobian(c):
    size, exponent = {}, {}
    qv = tuple(var(i) for i in range(4))
    units = [tuple(int(i == a) for i in range(4)) for a in range(4)]
    for l in range(LMAX + 1):
        den, dm = c.dmat(l)
        n = 2 * l + 1
        jac = [[[diff(p, mu) for p in r] for r in dm] for mu in range(4)]
        at_one = [evalmat(jm, units[0]) for jm in jac]
        gen = c.generators(l)
        stored = c.sec("p1_generators")[str(l)]
        c.need(at_one[0] == identity(n, 2 * l * den), "radial derivative at 1, l=%d" % l)
        for a in range(3):
            c.need([[Fraction(t) for t in r] for r in stored[a]] == gen[a],
                   "stored generator l=%d axis %d" % (l, a))
            c.need(at_one[a + 1] == scale(gen[a], 2 * den),
                   "derivative at the identity is not 2J, l=%d axis %d" % (l, a))
            c.need((l == 0) == (not any(t for r in gen[a] for t in r)), "generator vanishing")
            b, e = (a + 1) % 3, (a + 2) % 3
            ab, ba = matmul(gen[a], gen[b]), matmul(gen[b], gen[a])
            c.need([[s - t for s, t in zip(u, v)] for u, v in zip(ab, ba)] == gen[e],
                   "commutator [J_a, J_b] = J_c, l=%d" % l)
            c.need(transpose(gen[a]) == scale(gen[a], -1), "generator is antisymmetric")
        cas = [[sum(m[i][j] for m in [matmul(g, g) for g in gen]) for j in range(n)]
               for i in range(n)]
        c.need(cas == identity(n, -l * (l + 1)), "Casimir")
        # global frame identity: derivative along q e_a equals D(q) dD(e_a)
        for a in range(4):
            field = qmul(qv, tuple(P.of(t) for t in units[a]))
            for i in range(n):
                for j in range(n):
                    left = psum([P.of(field[mu]) * jac[mu][i][j] for mu in range(4)]) * den
                    right = psum([dm[i][k] * at_one[a][k][j] for k in range(n)
                                  if at_one[a][k][j]])
                    c.need(left == right, "frame identity l=%d a=%d" % (l, a))
        # uniform Jacobian: sum of squares is a scalar matrix
        seen = {}
        for q in [(1, 0, 0, 0), (2, 0, 0, 0), (1, 2, -1, 3), (0, 2, 5, 1)]:
            tot = [[0] * n for _ in range(n)]
            for mu in range(4):
                m = evalmat(jac[mu], q)
                mm = matmul(transpose(m), m)
                tot = [[s + t for s, t in zip(u, v)] for u, v in zip(tot, mm)]
            w = 4 * l * (2 * l + 1) * qnorm2(q) ** max(2 * l - 1, 0) * den * den
            c.need(tot == identity(n, w), "uniform Jacobian identity l=%d" % l)
            seen[q] = tot[0][0]
        size[l] = Fraction(seen[(1, 0, 0, 0)], den * den)
        c.fact("P1.jacobian_square.l%d" % l, fmt(size[l]))
        if l:
            exponent[l] = log2_exact(Fraction(seen[(2, 0, 0, 0)], seen[(1, 0, 0, 0)]))
    # the printed formula A l (B l + 1) is read off from the measured constants
    lead = (size[2] - 2 * size[1]) * Fraction(1, 2)
    slope = size[1] - lead
    c.need(all(lead * l * l + slope * l == v for l, v in size.items()), "quadratic in l")
    ratio = Fraction(lead.numerator * slope.denominator, lead.denominator * slope.numerator)
    c.fact("P1.jacobian_formula", "%sl(%sl+1)" % (fmt(slope), fmt(ratio)))
    c.fact("P1.jacobian_exponent", linear_text(exponent, "l"))


def valuation(p):
    """Order of vanishing at 0 of a one variable polynomial."""
    return min(expo(k, 0) for k in p.d)


def chk_p1_chart_blowup(c):
    s = var(0)
    # s = tan(theta/2): tr R = N/E, with E = 1 + s^2 and N = 3 - s^2
    e, nn = 1 + s * s, 3 - s * s
    r = rotation((P.of(1), s, P(), P()))
    c.need(r[0][0] + r[1][1] + r[2][2] == nn, "trace in the half angle parameter")
    # 4 sin^2(theta) = (3 - t)(1 + t) and (d theta/dt)^2 = 1/that
    a = (3 * e - nn) * (e + nn)
    c.need(a == 16 * s * s, "(3-t)(1+t) E^2 = 16 s^2")
    c.need(valuation(a) == 2, "order of the pole of the squared derivative")
    c.fact("P1.pole_order_squared", valuation(a))
    # sin(theta) = 2s/E; d cos(theta)/dt = -sin(theta) * (-1/(2 sin(theta)))
    c.need(4 * (2 * s) ** 2 == a, "4 sin^2 agrees")
    # derivative of t along the circle, dt/ds = -8s/E^2, dtheta/ds = 2/E
    dt = diff(nn, 0) * e - nn * diff(e, 0)
    c.need(dt == -8 * s, "dt/ds")
    c.need(dt * dt == 4 * a, "chain rule (dt/ds)^2 (dtheta/dt)^2 = (dtheta/ds)^2")
    # the composite is the constant 1/2: common factor s cancels, 0/0 at s = 0
    num, den = 2 * s * e, 2 * (2 * s) * e
    c.need(2 * num == den and evalp(num, (0,)) == 0 and evalp(den, (0,)) == 0,
           "the composite derivative is a removable 0/0 with value 1/2")
    c.fact("P1.composite_limit", fmt(Fraction(1, 2)))
    # rotation axis k/|k| at k = s n0: derivative (I - n0 n0^T)/s, a genuine pole
    n0 = (Fraction(2, 3), Fraction(1, 3), Fraction(2, 3))
    c.need(dot(n0, n0) == 1, "unit vector")
    for h in (Fraction(1), Fraction(1, 10), Fraction(1, 1000)):
        k = [h * t for t in n0]
        length = h
        jac = [[(int(i == j) * length * length - k[i] * k[j]) * Fraction(1, length ** 3)
                for j in range(3)] for i in range(3)]
        c.need(all(jac[i][j] * length + n0[i] * n0[j] == int(i == j)
                   for i in range(3) for j in range(3)), "implicit derivative of n |k| = k")
        fro = sum(t * t for row in jac for t in row)
        c.need(fro == Fraction(2, h * h), "axis derivative has order one pole")
    # Angle along the signed line k = h n0.  On the side sign * h > 0 one has
    # tan(theta/2) = sign * h, so with E = 1 + h^2
    #   cos(theta) = (1 - h^2)/E,  sin(theta) = 2 sign h/E >= 0,
    # and sin(theta) dtheta/dh = -d cos(theta)/dh.  All identities are in Z[h].
    slopes = []
    for sign in (1, -1):
        t = sign * s
        cosine, sine = 1 - t * t, 2 * t
        c.need(cosine * cosine + sine * sine == e * e, "point of the unit circle")
        c.need(evalp(sine, (sign,)) > 0 and valuation(sine) == 1, "side of the origin")
        right = -(diff(cosine, 0) * e - cosine * diff(e, 0))
        # right/E^2 = (sine/E) (slope/E) with a constant slope
        slope = Fraction(right.d[1], sine.d[1])
        c.need(right == sine * slope, "dtheta/dh = slope/(1 + h^2) as an identity in h")
        slopes.append(Fraction(slope, evalp(e, (0,))))
    c.need(slopes == [2, -2], "one sided slopes of the angle at R = I")
    c.fact("P1.angle_slopes", ",".join(fmt(t) for t in slopes))


def series_mul(a, b, n):
    r = [Fraction(0)] * (n + 1)
    for i, x in enumerate(a[:n + 1]):
        if x:
            for j, y in enumerate(b[:n + 1 - i]):
                r[i + j] += x * y
    return r


def taylor_coeffs(n):
    return [Fraction(4 ** k * factorial(k) ** 2, factorial(2 * k + 1)) for k in range(n + 1)]


def pade(a, m):
    """Diagonal [m/m] approximant of the series a: (p, q) with q[0] = 1."""
    rows = [[a[m + i - j] for j in range(1, m + 1)] + [-a[m + i]] for i in range(1, m + 1)]
    for i in range(m):
        p = next(r for r in range(i, m) if rows[r][i])
        rows[i], rows[p] = rows[p], rows[i]
        inv = Fraction(rows[i][i].denominator, rows[i][i].numerator)
        rows[i] = [t * inv for t in rows[i]]
        for r in range(m):
            if r != i:
                rows[r] = [s - rows[r][i] * t for s, t in zip(rows[r], rows[i])]
    q = [Fraction(1)] + [rows[i][m] for i in range(m)]
    p = [sum(q[j] * a[i - j] for j in range(i + 1)) for i in range(m + 1)]
    return p, q


def chk_p1_chart_series(c):
    s = c.sec("p1_charts")
    n = 12
    a = [Fraction(t) for t in s["taylor"]]
    c.need(len(a) == n + 1 and a == taylor_coeffs(n), "Taylor coefficients of f")
    for k in range(1, n + 1):
        c.need((2 * k + 1) * a[k] == 2 * k * a[k - 1], "recursion from the differential equation")
        c.need(0 < a[k] < a[k - 1], "coefficients decrease")
    # 2u(1-u) f' + (1-2u) f = 1 coefficientwise
    for k in range(n + 1):
        v = (2 * k + 1) * a[k] - (2 * (k - 1) + 2) * (a[k - 1] if k else 0)
        c.need(v == (1 if k == 0 else 0), "differential equation")
    # f(sin^2(th/2)) sin(th) = th as formal power series in th
    o = 24
    sin = [Fraction((-1) ** (k // 2), factorial(k)) if k & 1 else Fraction(0)
           for k in range(o + 1)]
    cos = [Fraction((-1) ** (k // 2), factorial(k)) if not k & 1 else Fraction(0)
           for k in range(o + 1)]
    u = [(int(k == 0) - t) * Fraction(1, 2) for k, t in enumerate(cos)]
    acc, pw = [Fraction(0)] * (o + 1), [Fraction(1)] + [Fraction(0)] * o
    for t in a:
        acc = [x + t * y for x, y in zip(acc, pw)]
        pw = series_mul(pw, u, o)
    c.need(series_mul(acc, sin, o) == [Fraction(int(k == 1)) for k in range(o + 1)],
           "logarithm series identity")
    for m in (1, 2):
        p = [Fraction(t) for t in s["pade"][str(m)]["p"]]
        q = [Fraction(t) for t in s["pade"][str(m)]["q"]]
        c.need(len(p) == len(q) == m + 1 and q[0] == 1, "Pade shape")
        err = [x - y for x, y in zip(series_mul(q, a, 2 * m + 1),
                                     p + [Fraction(0)] * (m + 1))]
        c.need(not any(err[:2 * m + 1]) and err[-1] > 0, "Pade order of contact m=%d" % m)
        c.need(Fraction(s["pade"][str(m)]["error"]) == err[-1], "Pade leading error")
        # The denominator is positive on [0, 3/4], that is for angles up to 2 pi/3.
        # q' has degree at most one, so its largest value on the interval is at an
        # end point; both are negative, so q decreases and its minimum is q(3/4).
        end = Fraction(3, 4)
        c.need(len(q) <= 3, "derivative of the Pade denominator is affine")
        slope = [sum(k * x * t ** (k - 1) for k, x in enumerate(q) if k) for t in (0, end)]
        c.need(max(slope) < 0, "Pade denominator decreases on the interval")
        least = sum(x * end ** k for k, x in enumerate(q))
        c.need(least > 0, "Pade denominator positive on the interval")
        c.fact("P1.pade%d_least_denominator" % m, fmt(least))
        c.fact("P1.pade%d_p" % m, ",".join(fmt(t) for t in p))
        c.fact("P1.pade%d_q" % m, ",".join(fmt(t) for t in q))
        c.fact("P1.pade%d_error" % m, fmt(err[-1]))
    c.fact("P1.taylor", ",".join(fmt(t) for t in a[:5]))


def chk_p1_rational_charts(c):
    q = tuple(var(i) for i in range(4))
    r, n2 = rotation(q), norm_poly()
    tr = r[0][0] + r[1][1] + r[2][2]
    w = q[0]
    c.need(tr + n2 == 4 * w * w, "1 + tr R = 4 w^2")
    vee = (r[2][1] - r[1][2], r[0][2] - r[2][0], r[1][0] - r[0][1])
    for i in range(3):
        c.need(vee[i] == 4 * w * q[i + 1], "vee(R - R^T) = 4 w (x,y,z)")
    # Veronese: 4 q q^T is linear in the entries of R (and |q|^2)
    d = [n2 + tr] + [n2 + 2 * r[i][i] - tr for i in range(3)]
    for i in range(4):
        c.need(d[i] == 4 * q[i] * q[i], "diagonal of 4 q q^T")
    for i in range(3):
        j = (i + 1) % 3
        c.need(r[i][j] + r[j][i] == 4 * q[i + 1] * q[j + 1], "off diagonal of 4 q q^T")
    c.need(d[0] + d[1] + d[2] + d[3] == 4 * n2, "the four charts cover: diagonal sums to 4")
    # Cayley chart k = vee/(1+tr): derivative at R = I in direction A is vee(A - A^T)/4
    for a in range(9):
        m = [[int(3 * i + j == a) for j in range(3)] for i in range(3)]
        v = (m[2][1] - m[1][2], m[0][2] - m[2][0], m[1][0] - m[0][1])
        t = m[0][0] + m[1][1] + m[2][2]
        # first order expansion along R = I + h A, with h the variable below
        h = var(0)
        trace = 3 + h * t
        for x in v:
            lead = h * x - (1 + trace) * h * Fraction(x, 4)
            c.need(not diff(lead, 0) or evalp(diff(lead, 0), (0,)) == 0,
                   "Cayley differential at the identity is vee(A - A^T)/4")
            f0, f1 = taylor_coeffs(1)
            log = (f0 + (3 - trace) * Fraction(1, 4) * f1) * h * x * Fraction(1, 2)
            c.need(evalp(diff(log, 0), (0,)) == Fraction(x, 2),
                   "logarithm differential at the identity is vee(A - A^T)/2")
    # round trip on exact rational rotations
    for (a, n) in UNIT_Q:
        rr = scale(rotation(a), Fraction(1, n * n))
        t = 1 + rr[0][0] + rr[1][1] + rr[2][2]
        inv = Fraction(t.denominator, t.numerator)
        k = [(rr[2][1] - rr[1][2]) * inv, (rr[0][2] - rr[2][0]) * inv, (rr[1][0] - rr[0][1]) * inv]
        c.need(k == [Fraction(a[i], a[0]) for i in (1, 2, 3)], "Cayley chart round trip")
        back = rotation((Fraction(1), *k))
        s = 1 + dot(k, k)
        c.need(back == scale(rr, s), "Cayley inverse")


def cg_triples():
    return [(a, b, L) for a in range(LMAX + 1) for b in range(LMAX + 1)
            for L in range(abs(a - b), min(a + b, LMAX) + 1)]


def cg_dense(c, t):
    def make():
        s = c.sec("p1_cg")["%d,%d,%d" % t]
        a, b, L = t
        m = [[0] * ((2 * a + 1) * (2 * b + 1)) for _ in range(2 * L + 1)]
        for r, i, j, v in s["entries"]:
            m[r][i * (2 * b + 1) + j] = v
        return s["norm"], m
    return c.get(("cg", t), make)


def make_cg(fa, fb, fl, wl, k):
    """Primitive integer coupling matrix from the k-th transvectant."""
    unit = ipow(-k)
    rows = [[None] * (len(fa) * len(fb)) for _ in fl]
    for i, f in enumerate(fa):
        for j, g in enumerate(fb):
            h = transvectant(f, g, k)
            for r, b in enumerate(fl):
                v = Z(0)
                for m, t in enumerate(h):
                    if t and b[m]:
                        v = v + t * b[m].conj() * wl[m]
                v = v * unit
                if v.im:
                    raise CheckFailure("coupling matrix is not rational")
                rows[r][i * len(fb) + j] = v.re
    g = gcd(*[v for r in rows for v in r])
    lead = next(v for r in rows for v in r if v)
    g = g if lead > 0 else -g
    return [[v // g for v in r] for r in rows]


def kron_apply(cm, da, db):
    """Compute C (A tensor B) without forming the Kronecker product."""
    na, nb = len(da), len(db)
    out = []
    for r in cm:
        blk = [r[i * nb:(i + 1) * nb] for i in range(na)]
        half = matmul(blk, db)
        out.append([x for row in matmul(transpose(da), half) for x in row])
    return out


def chk_p1_cg_equivariance(c):
    trip = cg_triples()
    c.need(sorted(c.sec("p1_cg")) == sorted("%d,%d,%d" % t for t in trip), "coupling list")
    classes = {}
    pts = [(1, 1, 1, 1), (1, -1, 1, 1), (3, 4, 0, 0), (1, 2, 2, 4), (2, 3, 6, 0), (1, -2, 3, 5)]
    for t in trip:
        a, b, L = t
        norm, cm = cg_dense(c, t)
        c.need(gcd(*[v for r in cm for v in r]) == 1, "coupling is not primitive")
        c.need(matmul(cm, transpose(cm)) == identity(2 * L + 1, norm), "C C^T = c I at %s" % (t,))
        ga, gb, gl = c.igenerators(a), c.igenerators(b), c.igenerators(L)
        for x in range(3):
            lhs = kron_apply(cm, ga[x], identity(2 * b + 1))
            rhs = kron_apply(cm, identity(2 * a + 1), gb[x])
            tot = [[u + v for u, v in zip(r, s)] for r, s in zip(lhs, rhs)]
            c.need(tot == matmul(gl[x], cm), "infinitesimal equivariance at %s" % (t,))
        k = a + b - L
        da, db, dl = c.dmat(a)[0], c.dmat(b)[0], c.dmat(L)[0]
        for q in pts:
            lhs = scale(kron_apply(cm, c.dval(a, q), c.dval(b, q)), dl)
            rhs = scale(matmul(c.dval(L, q), cm), qnorm2(q) ** k * da * db)
            c.need(lhs == rhs, "finite equivariance at %s q=%s" % (t, q))
        # literal statement on the unit sphere
        for q, n in UNIT_Q[:3]:
            # C (Ua x Ub) = UL C for the unit quaternion q/n, denominators cleared
            lhs = scale(kron_apply(cm, c.dval(a, q), c.dval(b, q)), dl * n ** (2 * L))
            rhs = scale(matmul(c.dval(L, q), cm), da * db * n ** (2 * a + 2 * b))
            c.need(lhs == rhs, "unit sphere equivariance")
        classes[t] = squarefree(norm)
    c.need(classes[(1, 1, 1)] == 2 and classes[(1, 1, 0)] == 3, "norm classes of 1x1")
    # the cutoff printed in the text is the largest degree of the couplings tested above
    top = max(max(t) for t in classes)
    c.need(set(classes) == {t for t in product(range(top + 1), repeat=3)
                            if abs(t[0] - t[1]) <= t[2] <= t[0] + t[1]},
           "every coupling up to the largest degree was tested")
    c.fact("P1.cg_max_degree", top)
    c.fact("P1.cg_count", len(trip))
    c.fact("P1.cg_rational_isometries", sum(1 for v in classes.values() if v == 1))
    c.fact("P1.cg_irrational_isometries", sum(1 for v in classes.values() if v != 1))
    c.fact("P1.cg_class.1,1,1", classes[(1, 1, 1)])
    c.fact("P1.cg_class.1,1,2", classes[(1, 1, 2)])
    c.fact("P1.cg_class.2,2,3", classes[(2, 2, 3)])
    # symbolic identity in q for the smallest couplings, with the norm factor
    for t in [(1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 2, 2)]:
        a, b, L = t
        norm, cm = cg_dense(c, t)
        (da, ma), (db, mb), (dl, ml) = c.dmat(a), c.dmat(b), c.dmat(L)
        nb = 2 * b + 1
        f = norm_poly() ** (a + b - L) * (da * db)
        rhs = polymatmul(ml, cm)
        for r in range(2 * L + 1):
            for i in range(2 * a + 1):
                for j in range(nb):
                    lhs = psum([ma[x][i] * mb[y][j] * cm[r][x * nb + y]
                                for x in range(2 * a + 1) for y in range(nb)
                                if cm[r][x * nb + y]])
                    c.need(lhs * dl == rhs[r][i * nb + j] * f, "symbolic equivariance %s" % (t,))


def racah_square(l1, m1, l2, m2, L, M):
    """Signed square of <l1 m1 l2 m2 | L M> by the Racah sum, as a Fraction."""
    if m1 + m2 != M or abs(M) > L:
        return Fraction(0)
    f = factorial
    pre = Fraction((2 * L + 1) * f(l1 + l2 - L) * f(l1 - l2 + L) * f(-l1 + l2 + L),
                   f(l1 + l2 + L + 1))
    pre *= f(l1 + m1) * f(l1 - m1) * f(l2 + m2) * f(l2 - m2) * f(L + M) * f(L - M)
    s = Fraction(0)
    for k in range(0, l1 + l2 - L + 1):
        a = [k, l1 + l2 - L - k, l1 - m1 - k, l2 + m2 - k, L - l2 + m1 + k, L - l1 - m2 + k]
        if min(a) >= 0:
            d = 1
            for t in a:
                d *= f(t)
            s += Fraction((-1) ** k, d)
    return pre * s * abs(s)


def chk_p1_cg_racah(c):
    rows = 0
    for (a, b, L) in cg_triples():
        k = a + b - L
        const = None
        wa, wb, wl = [[Fraction(1, factorial(2 * l - i) * factorial(i)) for i in range(2 * l + 1)]
                      for l in (a, b, L)]
        total = {}
        for i in range(2 * a + 1):
            for j in range(2 * b + 1):
                m = i + j - k
                if not 0 <= m <= 2 * L:
                    continue
                t = tcoef(2 * a, i, 2 * b, j, k)
                inv = Fraction(wl[m].denominator, wl[m].numerator)
                sq = t * abs(t) * wa[i] * wb[j] * inv
                ra = racah_square(a, a - i, b, b - j, L, L - m)
                if const is None and ra:
                    const = Fraction(sq.numerator * ra.denominator, sq.denominator * ra.numerator)
                    c.need(const != 0, "transvectant constant")
                c.need(ra == 0 and sq == 0 or const is not None and sq == const * ra,
                       "transvectant versus Racah at %s" % ((a, b, L, i, j),))
                total[m] = total.get(m, 0) + abs(ra)
                rows += 1
        c.need(all(v == 1 for v in total.values()) and len(total) == 2 * L + 1,
               "Racah rows are normalised")
    c.fact("P1.racah_entries", rows)


def chk_p1_cg_completeness(c):
    for a in range(3):
        for b in range(3):
            n = (2 * a + 1) * (2 * b + 1)
            tot = [[Fraction(0)] * n for _ in range(n)]
            for L in range(abs(a - b), a + b + 1):
                norm, cm = cg_dense(c, (a, b, L))
                for r in cm:
                    nz = [(i, v) for i, v in enumerate(r) if v]
                    for i, v in nz:
                        for j, w in nz:
                            tot[i][j] += Fraction(v * w, norm)
            c.need(tot == identity(n), "completeness for (%d,%d)" % (a, b))


# ============================================================ Pillar 2 checks
def clouds(c):
    return {k: [tuple(x) for x in v["points"]] for k, v in c.sec("p2_templates").items()}


def chk_p2_templates(c):
    cl = clouds(c)
    c.need(cl == {k: [tuple(x) for x in v] for k, v in templates().items()}, "template coordinates")
    for name, x in cl.items():
        c.need(all(type(t) is int for p in x for t in p) and len(set(x)) == len(x), "integers")
        c.need(all(sum(p[i] for p in x) == 0 for i in range(3)), "centroid of %s" % name)
        rot, imp = isometries(x)
        s = c.sec("p2_templates")[name]
        c.need([rot, imp] == s["symmetry"], "symmetry count of %s" % name)
        c.need((imp == 0) == (name[0] == "T"), "chirality of %s" % name)
        shells = sorted({dot(p, p) for p in x})
        c.need(shells == s["shells"], "shells of %s" % name)
        key = name.split("_")[0]
        c.fact("P2.symmetry.%s" % key, "%d,%d" % (rot, imp))
        c.fact("P2.points.%s" % key, len(set(x)))
        c.fact("P2.shells.%s" % key, ",".join(map(str, shells)))


def chk_p2_parity(c):
    for name, x in clouds(c).items():
        y = neg(x)
        mx = {(l, a): multipole(x, l, a) for l in range(5) for a in range(3)}
        my = {(l, a): multipole(y, l, a) for l in range(5) for a in range(3)}
        for (l, a), f in mx.items():
            g = my[(l, a)]
            c.need(all(not (s * (-1) ** l + t * -1) for s, t in zip(f, g)),
                   "multipole parity (-1)^l")
        dx = [dot(tuple(s - t for s, t in zip(p, q)), tuple(s - t for s, t in zip(p, q)))
              for p in x for q in x]
        dy = [dot(tuple(s - t for s, t in zip(p, q)), tuple(s - t for s, t in zip(p, q)))
              for p in y for q in y]
        c.need(dx == dy, "distance matrices")
        some = False
        for t in EVEN_TRIPLES:
            for ch in ((0, 0, 0), (0, 1, 2), (1, 0, 1)):
                v, bad = triple(*[mx[(l, a)] for l, a in zip(t, ch)])
                w, bad2 = triple(*[my[(l, a)] for l, a in zip(t, ch)])
                c.need(not bad and not bad2 and v == w, "even contraction %s on %s" % (t, name))
                some = some or v != 0
        c.need(some, "all even contractions vanish on %s" % name)
    c.fact("P2.even_triples", len(EVEN_TRIPLES))


def chk_p2_vector_forms(c):
    x, y, z = [tuple(var(3 * i + j) for j in range(3)) for i in range(3)]
    d = det3(x, y, z)
    xy, xz, yz = dot(x, y), dot(x, z), dot(y, z)
    yy, zz = dot(y, y), dot(z, z)
    f = {l: [fpow(linear_form(t), l) for t in (x, y, z)] for l in range(1, 5)}
    s = c.sec("p2_kernels")
    want = {
        "111": (triple(f[1][0], f[1][1], f[1][2]), d),
        "122": (triple(f[1][0], f[2][1], f[2][2]), d * yz),
        "223": (triple(f[2][0], f[2][1], f[3][2]), d * (5 * xz * yz - xy * zz)),
        "234": (triple(f[2][0], f[3][1], f[4][2]),
                d * (7 * xz * yz * yz - 2 * xy * yz * zz - xz * yy * zz)),
    }
    for k, ((v, bad), p) in want.items():
        c.need(not P.of(bad), "kernel %s is not of pure type" % k)
        c.need(s[k] != 0 and P.of(v) == p * s[k], "polarised kernel %s" % k)
        c.fact("P2.kernel.%s" % k, s[k])


def chk_p2_rotation(c):
    cl = clouds(c)
    dens = []
    for q, n in UNIT_Q:
        den = 1
        for t in [Fraction(v, n * n) for r in rotation(q) for v in r]:
            den = den * t.denominator // gcd(den, t.denominator)
        dens.append(den)
    c.fact("P2.rotation_denominators", ",".join(map(str, dens)))
    for name, (t, ch) in LADDER.items():
        x = cl[name]
        base, _ = triple(*[multipole(x, l, a) for l, a in zip(t, ch)])
        avg = Fraction(0)
        for q, n in UNIT_Q:
            c.need(qnorm2(q) == n * n, "rational unit quaternion")
            y = rotate(x, q, n)
            c.need([dot(p, p) for p in y] == [dot(p, p) for p in x], "rotation is an isometry")
            v, bad = triple(*[multipole(y, l, a) for l, a in zip(t, ch)])
            c.need(v == base and not bad, "rotation invariance on %s" % name)
            w, _ = triple(*[multipole(neg(y), l, a) for l, a in zip(t, ch)])
            avg += v + w
        c.need(avg == 0, "average over both components of O(3)")


def chk_p2_pseudoscalars(c):
    for name, (t, ch) in LADDER.items():
        s = c.sec("p2_templates")[name]
        x = clouds(c)[name]
        v, bad = triple(*[multipole(x, l, a) for l, a in zip(t, ch)])
        w, _ = triple(*[multipole(neg(x), l, a) for l, a in zip(t, ch)])
        c.need(not bad and v != 0 and w == -v, "sign flip on %s" % name)
        c.need(s["value"] == v and s["triple"] == list(t) and s["channels"] == list(ch),
               "stored value on %s" % name)
        c.fact("P2.value.%s" % name.split("_")[0], v)
        c.fact("P2.margin.%s" % name.split("_")[0], abs(v - w))
    for name, x in clouds(c).items():
        d = det3(*x[:3])
        c.need(d != 0 and det3(*neg(x)[:3]) == -d, "labelled determinant on %s" % name)


def chk_p2_antisymmetry(c):
    # kernels with a repeated degree are antisymmetric, so one channel gives zero
    p, q, r = (1, 2, 3), (2, -1, 5), (-3, 1, 1)
    rep = [t for t in ODD_TRIPLES if len(set(t)) < 3]
    dis = [t for t in ODD_TRIPLES if len(set(t)) == 3]
    for t in rep:
        i = 0 if t[0] == t[1] else 1
        pts = [p, q, r]
        fs = [fpow(linear_form(x), l) for x, l in zip(pts, t)]
        pts[i], pts[i + 1] = pts[i + 1], pts[i]
        gs = [fpow(linear_form(x), l) for x, l in zip(pts, t)]
        v, w = triple(*fs)[0], triple(*gs)[0]
        c.need(v == -w and v != 0, "antisymmetry of %s" % (t,))
    c.need(min(dis, key=sum) == (2, 3, 4) and sum(1 for t in dis if sum(t) == 9) == 1,
           "smallest odd triple with distinct degrees")
    c.need(all(sum(t) >= 9 for t in dis), "distinct odd triples have sum at least 9")
    cl = clouds(c)
    for name in ("T1_generic_tetrahedron", "T3_six_atom_D2", "T5_twelve_atom_T"):
        for t in rep:
            v, _ = triple(*[multipole(cl[name], l) for l in t])
            c.need(v == 0, "single channel %s on %s" % (t, name))
    # a single shell makes all radial channels proportional
    x = cl["T4_disphenoid_D2"]
    c.need(len({dot(v, v) for v in x}) == 1, "disphenoid lies on one sphere")
    for t in rep:
        c.need(odd_vanishes(x, t, 2), "single shell %s" % (t,))
    c.fact("P2.first_distinct", tri_name(min(dis, key=sum)))
    c.fact("P2.odd_triples_sum13", len(ODD_TRIPLES))
    c.fact("P2.odd_distinct_sum13", len(dis))


def chk_p2_ladder(c):
    cl = clouds(c)
    order = sorted(ODD_TRIPLES, key=lambda t: (sum(t), t))
    table = c.sec("p2_ladder")
    for name, (t, _) in LADDER.items():
        x = cl[name]
        first = None
        for u in order:
            if sum(u) > sum(t):
                break
            if not odd_vanishes(x, u):
                first = u
                break
        c.need(first == t, "first surviving odd triple on %s is %s" % (name, first))
        c.need(table[name] == {"first": list(t), "vanishing": [list(u) for u in order
                                                               if sum(u) < sum(t)]},
               "ladder table for %s" % name)
        c.fact("P2.first.%s" % name.split("_")[0], tri_name(first))
    for a in range(1, 4):
        x = cl["T3_six_atom_D2"]
        c.need(is_zero_form(multipole(x, 1, a)), "dipoles of the D2 cluster")
        c.need(not is_zero_form(multipole(cl["T2_peroxide_C2"], 1, a)), "dipoles of T2")
        for l in (1, 2, 5):
            c.need(is_zero_form(multipole(cl["T5_twelve_atom_T"], l, a - 1)), "T orbit l=%d" % l)
    c.need(is_zero_form(multipole(cl["T2_peroxide_C2"], 1, 0)), "T2 is centred")


def poly_from(rows):
    return P({pack(r[:-1]): r[-1] for r in rows})


def chk_p2_closed_forms(c):
    a, b, e, d = (var(i) for i in range(4))
    s = c.sec("p2_closed_forms")
    aa, bb, ee, dd = a * a, b * b, e * e, d * d
    vander = (aa - bb) * (bb - ee) * (ee - aa)
    r2 = aa + bb + ee
    orb = d2_orbit(a, b, e)
    # disphenoid
    v, bad = triple(multipole(orb, 2), multipole(orb, 3), multipole(orb, 4))
    c.need(not P.of(bad) and P.of(v) == a * b * e * vander * s["disphenoid_234"],
           "disphenoid closed form")
    # six atoms: orbit plus an axial pair
    six = orb + [(d, P(), P()), (-d, P(), P())]
    v, bad = triple(multipole(six, 2, 0), multipole(six, 2, 1), multipole(six, 3))
    c.need(not P.of(bad) and P.of(v) == a * b * e * dd * (dd - r2) * (bb - ee) * s["six_atom_223"],
           "six atom closed form")
    # twelve atoms
    tw = t_orbit(a, b, e)
    v, bad = triple(multipole(tw, 3), multipole(tw, 4), multipole(tw, 6))
    quart = 2 * (aa * aa + bb * bb + ee * ee) - 6 * (aa * bb + bb * ee + ee * aa)
    c.need(5 * (aa * aa + bb * bb + ee * ee) - 3 * r2 * r2 == quart, "cubic harmonic")
    c.need(not P.of(bad) and P.of(v) == a * b * e * vander * quart * s["twelve_atom_346"],
           "twelve atom closed form")
    # the lists above keep coinciding points; for generic parameters there are none
    examples = (d2_orbit(1, 2, 3), d2_orbit(1, 2, 3) + [(2, 0, 0), (-2, 0, 0)], t_orbit(1, 2, 3))
    c.need([len(set(x)) for x in examples] == [len(orb), len(six), len(tw)],
           "generic families have distinct points")
    c.fact("P2.distinct.O.1,0,0", len(set(d2_orbit(1, 0, 0))))
    c.fact("P2.distinct.axial.1,2,3,0", len(set(d2_orbit(1, 2, 3) + 2 * [(0, 0, 0)])))
    c.fact("P2.distinct.T.1,1,1", len(set(t_orbit(1, 1, 1))))
    # multipoles that vanish identically in the parameters
    for l in (1,):
        for ch in range(3):
            c.need(is_zero_form(multipole(orb, l, ch)) and is_zero_form(multipole(six, l, ch)),
                   "dipole of a D2 orbit")
    for l in (1, 2, 5):
        c.need(is_zero_form(multipole(tw, l)), "T orbit multipole l=%d" % l)
    for k in ("disphenoid_234", "six_atom_223", "twelve_atom_346", "disphenoid_2223"):
        c.need(type(s[k]) is int and s[k] != 0, "constant %s" % k)
        c.fact("P2.closed.%s" % k, s[k])


CITED_RATIO = 4  # equation 16 of [HKL] prints the quartic factor as U - 4P


def chk_p2_quartic(c):
    """The quartic factor of I_346 on T(a,b,c), measured on explicit clouds.

    U = a^4+b^4+c^4 and P = a^2b^2+b^2c^2+c^2a^2.  The factor is determined from
    two clouds, tested on two more, and compared with the printed U - 4P."""
    def parts(x):
        a, b, e = [t * t for t in x]
        return a * a + b * b + e * e, a * b + b * e + e * a

    def measured(x):
        a, b, e = x
        v, bad = triple(*[multipole(t_orbit(a, b, e), l) for l in (3, 4, 6)])
        c.need(not bad, "I_346 is of pure type")
        aa, bb, ee = a * a, b * b, e * e
        return Fraction(v, a * b * e * (aa - bb) * (bb - ee) * (ee - aa))

    one, two = (1, 2, 3), (1, 2, 4)
    (u1, p1), (u2, p2) = parts(one), parts(two)
    m1, m2 = measured(one), measured(two)
    det = u1 * p2 - u2 * p1
    c.need(det != 0, "the two clouds determine the factor")
    k = c.sec("p2_closed_forms")["twelve_atom_346"]
    cu = Fraction(m1 * p2 - m2 * p1, det * k)
    cp = Fraction(u1 * m2 - u2 * m1, det * k)
    for x in ((2, 3, 5), (1, 3, 4)):
        u, p = parts(x)
        c.need(measured(x) == k * (cu * u + cp * p), "quartic factor at %s" % (x,))
    ratio = Fraction(-cp.numerator * cu.denominator, cp.denominator * cu.numerator)
    c.need(cu == 2 and ratio == 3, "the factor is 2(U - 3P)")
    true = [u - 3 * p for u, p in ((u1, p1), (u2, p2))]
    cited = [u - CITED_RATIO * p for u, p in ((u1, p1), (u2, p2))]
    c.need(m1 * true[1] == m2 * true[0], "clouds agree with U - 3P up to one constant")
    c.need(m1 * cited[1] != m2 * cited[0], "no constant makes the clouds agree with U - 4P")
    c.need(true[0] * cited[1] != true[1] * cited[0], "the two factors are not proportional")
    # M_4 is harmonic in (a,b,c), which forces the ratio 3
    def quartic(r):
        w = {(4, 0, 0): 1, (0, 4, 0): 1, (0, 0, 4): 1, (2, 2, 0): -r, (0, 2, 2): -r, (2, 0, 2): -r}
        return [w.get(m, 0) for m in monomials(4)]
    c.need([r for r in range(-6, 7) if not laplacian3(quartic(r), monomials(4))] == [3],
           "U - rP is harmonic only for r = 3")
    c.fact("P2.quartic.coefficients", "%s,%s" % (fmt(cu), fmt(cp)))
    c.fact("P2.quartic.ratio", fmt(ratio))
    c.fact("P2.quartic.cited_ratio", CITED_RATIO)
    for name, x, y in (("123", true[0], cited[0]), ("124", true[1], cited[1])):
        c.fact("P2.quartic.at_%s" % name, x)
        c.fact("P2.quartic.cited_at_%s" % name, y)


def chk_p2_band_limit(c):
    a, b, e = (var(i) for i in range(3))
    aa, bb, ee = a * a, b * b, e * e
    orb = d2_orbit(a, b, e)
    m2, m3 = multipole(orb, 2), multipole(orb, 3)
    sq = transvectant(m2, m2, 2)
    v, bad = triple(m2, sq, m3)
    # sq carries the factor i^2, so parity type is unchanged
    c.need(not P.of(bad), "quartic contraction is of pure type")
    c.need(P.of(v) == a * b * e * (aa - bb) * (bb - ee) * (ee - aa)
           * c.sec("p2_closed_forms")["disphenoid_2223"], "order four contraction 2,2,2;3")
    # with degrees at most two only the diagonal second moment is left:
    # the moments of the disphenoid and of its mirror image coincide
    for l in (0, 1, 2):
        for ch in range(3):
            f, g = multipole(orb, l, ch), multipole(neg(orb), l, ch)
            c.need(all(not (P.of(s.re) - t.re) and not (P.of(s.im) - t.im)
                       for s, t in zip(f, g)), "moments up to degree two see no chirality")
    c.need(any(P.of(s.re) - t.re or P.of(s.im) - t.im
               for s, t in zip(m3, multipole(neg(orb), 3))), "degree three separates")


def invariant_counts(centred, top):
    """Dimensions of SO(3) invariants, by degree, in the free algebra on M_{a,l}."""
    ser = {(0, 0): 1}
    for a in range(top // 2 + 1):
        for l in range(top + 1):
            d = 2 * a + l
            if d == 0 or d > top or (centred and d == 1):
                continue
            for m in range(-l, l + 1):
                new = {}
                for (g, k), v in ser.items():
                    j = 0
                    while g + j * d <= top:
                        key = (g + j * d, k + j * m)
                        new[key] = new.get(key, 0) + v
                        j += 1
                ser = new
    return [ser.get((g, 0), 0) - ser.get((g, 1), 0) for g in range(top + 1)]


DEGREE_TOP = 11


def first_odd_degree(dims, claimed):
    """Least odd degree with an invariant, and the empty odd degrees below it.

    Every odd degree from 1 to the end of the table is inspected; the claimed
    value is used only in the final comparison."""
    inspected, empty, least = [], [], None
    for g in range(1, len(dims), 2):
        inspected.append(g)
        if dims[g] and least is None:
            least = g
        elif least is None:
            empty.append(g)
    if inspected != [g for g in range(len(dims)) if g & 1]:
        raise CheckFailure("an odd degree was not inspected")
    if least != claimed:
        raise CheckFailure("first odd degree is %s, claimed %s" % (least, claimed))
    return least, empty


def chk_p2_min_degree(c):
    s = c.sec("p2_min_degree")
    for key, cen, first, below in (("uncentred", False, 7, [1, 3, 5]),
                                   ("centred", True, 9, [1, 3, 5, 7])):
        v = invariant_counts(cen, DEGREE_TOP)
        c.need(s[key] == v, "invariant dimensions %s" % key)
        least, empty = first_odd_degree(v, first)
        c.need(empty == below == s["empty_" + key], "odd degrees shown to be empty, %s" % key)
        for g in below:
            c.need(v[g] == 0, "an invariant of odd degree %d exists, %s" % (g, key))
        # the guard itself is tested: it must reject every planted counterexample
        for g in range(1, first, 2):
            planted = list(v)
            planted[g] = 1
            c.need(rejects(first_odd_degree, planted, first),
                   "guard misses a planted invariant of degree %d, %s" % (g, key))
            c.need(rejects(first_odd_degree, v, g), "guard accepts the false bound %d" % g)
        planted = list(v)
        planted[first] = 0
        c.need(rejects(first_odd_degree, planted, first), "guard misses an empty degree")
        c.fact("P2.count_%s" % key, ",".join(map(str, v)))
        c.fact("P2.min_degree_%s" % key, least)
        c.fact("P2.empty_odd_degrees_%s" % key, ",".join(map(str, empty)))
    # attained by four points: degree 1+2+(2+2) = 7 without centring
    x = [tuple(p) for p in s["witness_uncentred"]]
    c.need(len(x) == 4, "four points")
    v, bad = triple(multipole(x, 1), multipole(x, 2), multipole(x, 2, 1))
    c.need(not bad and v != 0 and v == s["value_uncentred"], "degree 7 witness")
    lam = 3
    y = [tuple(lam * t for t in p) for p in x]
    w, _ = triple(multipole(y, 1), multipole(y, 2), multipole(y, 2, 1))
    c.need(w == lam ** 7 * v, "witness has degree 7")
    # degree 2+3+4 = 9 with centring: the disphenoid
    z = clouds(c)["T4_disphenoid_D2"]
    v, _ = triple(multipole(z, 2), multipole(z, 3), multipole(z, 4))
    zz = [tuple(lam * t for t in p) for p in z]
    w, _ = triple(multipole(zz, 2), multipole(zz, 3), multipole(zz, 4))
    c.need(v != 0 and w == lam ** 9 * v and len(z) == 4, "degree 9 witness")
    c.fact("P2.value_uncentred", s["value_uncentred"])
    c.need(len(x) == len(z), "both bounds are attained by the same number of points")
    c.fact("P2.attaining_points", len(x))
    # with a fixed origin a nonzero value does not certify intrinsic chirality
    flat = [(1, 0, 0), (1, 1, 0), (0, 0, 1)]
    v, bad = triple(multipole(flat, 1), multipole(flat, 2), multipole(flat, 2, 1))
    c.need(not bad and v != 0, "three points with a nonzero value about the origin")
    centred = [tuple(3 * t - sum(p[i] for p in flat) for i, t in enumerate(q)) for q in flat]
    c.need(det3(*centred) == 0, "the centred triangle is planar")
    for t in ODD_TRIPLES:
        c.need(odd_vanishes(centred, t, 2), "the centred triangle is achiral")
    c.fact("P2.value_fixed_origin_triangle", v)


def chk_p2_controls(c):
    cl = clouds(c)
    for name in ("C1_regular_tetrahedron", "C2_mirror_disphenoid"):
        x = cl[name]
        c.need(det3(*x[:3]) != 0, "labelled determinant is nonzero although %s is achiral" % name)
        for t in ODD_TRIPLES:
            c.need(odd_vanishes(x, t, 2), "achiral control %s %s" % (name, t))
        c.fact("P2.control_det.%s" % name.split("_")[0], abs(det3(*x[:3])))


# ============================================================ Pillar 3 checks
def code_facts(c, name):
    n, hx, hz, lx, lz = c.code(name)
    return n, hx, hz, lx, lz


def chk_p3_complexes(c):
    built = codes()
    c.need(sorted(c.sec("p3_codes")) == sorted(built), "list of codes")
    for name, (n, hx, hz) in built.items():
        m, x, z, _, _ = c.code(name)
        c.need((m, x, z) == (n, hx, hz), "check matrices of %s" % name)
        c.need(all(0 < r < 1 << m for r in x + z), "row range")
        c.need(all(not parity(a & b) for a in x for b in z), "boundary of boundary, %s" % name)
        rx, rz = rank2(x), rank2(z)
        k = n - rx - rz
        s = c.sec("p3_codes")[name]
        c.need([rx, rz, k] == [s["rank_HX"], s["rank_HZ"], s["k"]], "ranks of %s" % name)
        c.need(k == (2 if name == "toric_3" else 1), "homology dimension of %s" % name)
        c.need(len(kernel2(z, n)) == n - rz, "kernel dimension of %s" % name)
        c.fact("P3.params.%s" % name, "%d,%d,%d" % (n, k, DIST[name]))
        c.fact("P3.ranks.%s" % name, "%d,%d" % (rx, rz))


def chk_p3_logicals(c):
    for name in sorted(c.sec("p3_codes")):
        n, hx, hz, lx, lz = c.code(name)
        k = c.sec("p3_codes")[name]["k"]
        c.need(len(lx) == len(lz) == k, "number of logicals of %s" % name)
        c.need(all(not syndrome(hz, v) for v in lx), "HZ LX^T = 0 for %s" % name)
        c.need(all(not syndrome(hx, v) for v in lz), "HX LZ^T = 0 for %s" % name)
        for i in range(k):
            for j in range(k):
                c.need(parity(lx[i] & lz[j]) == int(i == j), "LX LZ^T = I for %s" % name)
        c.need(rank2(hx + lx) == rank2(hx) + k and rank2(hz + lz) == rank2(hz) + k,
               "logicals are independent modulo stabilisers")
        c.need((lx, lz) == logical_basis(hx, hz, n), "canonical logical basis of %s" % name)


def chk_p3_equivalence(c):
    """Dimension proof of the equivalence theorem, for both chain types."""
    for name in sorted(c.sec("p3_codes")):
        n, hx, hz, lx, lz = c.code(name)
        for (sx, sz, ex, ez) in ((hx, hz, lx, lz), (hz, hx, lz, lx)):
            joint = sz + ez
            ker = kernel2(joint, n)
            c.need(all(not syndrome(sz, v) and not syndrome(ez, v) for v in ker), "joint kernel")
            c.need(len(ker) == rank2(sx), "dimension of the joint kernel, %s" % name)
            c.need(rank2(sx + ker) == rank2(sx), "joint kernel equals the row space, %s" % name)


def equivalent(basis, hz, lz, hx, e1, e2):
    """Return (pairing criterion, witness or None) for same syndrome chains."""
    z = e1 ^ e2
    pairing = not syndrome(lz, z)
    r, w = reduce_vec(basis, z)
    if r:
        return pairing, None
    return pairing, w


def chk_p3_exhaustive(c):
    pairs = 0
    for name in ("surface_d3", "color_d3"):
        n, hx, hz, lx, lz = c.code(name)
        basis = rref(hx)
        members = set(span(hx))
        ker = span(kernel2(hz, n))
        good = 0
        for e1 in range(1 << n):
            for z in ker:
                e2 = e1 ^ z
                p, w = equivalent(basis, hz, lz, hx, e1, e2)
                ok = z in members
                if p != ok or (w is not None) != ok or (ok and combine(hx, w) != z):
                    c.need(False, "criteria disagree on %s" % name)
                good += ok
                pairs += 1
        c.need(good == (1 << n) * len(members), "number of homologous pairs of %s" % name)
        c.need(len(ker) == len(members) << len(lx), "number of classes")
        # pairs with different syndromes are separated by a row of HZ
        for e1 in range(0, 1 << n, 7):
            for e2 in range(0, 1 << n, 11):
                same = syndrome(hz, e1) == syndrome(hz, e2)
                c.need(same == (not syndrome(hz, e1 ^ e2)), "syndrome is linear")
        c.fact("P3.exhaustive_pairs.%s" % name, (1 << n) * len(ker))
    c.cases += pairs


def chk_p3_structured(c):
    for name in ("surface_d5", "color_d5"):
        n, hx, hz, lx, lz = c.code(name)
        basis = rref(hx)
        members = set(span(hx))
        ker = span(kernel2(hz, n))
        good = 0
        for i, z in enumerate(ker):
            e1 = (i * 2654435761 + 12345) % (1 << n)
            p, w = equivalent(basis, hz, lz, hx, e1, e1 ^ z)
            ok = z in members
            c.need(p == ok and (w is not None) == ok and (not ok or combine(hx, w) == z),
                   "criteria disagree on %s" % name)
            good += ok
        c.need(good == len(members), "all cycles of %s" % name)
        c.fact("P3.cycles.%s" % name, len(ker))
    for name in ("surface_d7", "color_d7", "toric_3"):
        n, hx, hz, lx, lz = c.code(name)
        basis = rref(hx)
        gens = kernel2(hz, n)
        count = 0
        for r in range(4):
            for sel in combinations(gens, r):
                for lead in [0] + lx:
                    z = lead
                    for g in sel:
                        z ^= g
                    e1 = (count * 40503 + 977) % (1 << n)
                    p, w = equivalent(basis, hz, lz, hx, e1, e1 ^ z)
                    c.need((w is not None) == p and (w is None or combine(hx, w) == z),
                           "criteria disagree on %s" % name)
                    count += 1
        c.fact("P3.structured_cases.%s" % name, count)


def chk_p3_witness(c):
    s = c.sec("p3_witnesses")
    c.need(sorted(s) == sorted(DIST), "witness list")
    for name in sorted(s):
        n, hx, hz, lx, lz = c.code(name)
        w = s[name]
        e1, e2, e3 = w["e1"], w["e2"], w["e3"]
        c.need(syndrome(hz, e1) == syndrome(hz, e2) == syndrome(hz, e3) != 0,
               "witness chains share a nonzero syndrome")
        c.need(combine(hx, w["stabilizer"]) == e1 ^ e2 != 0, "stabiliser witness of %s" % name)
        c.need(0 <= w["stabilizer"] < 1 << len(hx), "witness range")
        c.need(syndrome(lz, e1 ^ e3) == w["pairing"] != 0, "obstruction witness of %s" % name)
        r, _ = reduce_vec(rref(hx), e1 ^ e3)
        c.need(r != 0, "e1 and e3 are not homologous")
        full = rank2(hx) == len(hx)
        c.need(full == (name != "toric_3"), "uniqueness of the stabiliser witness")


def matching_distance(n, checks, logical):
    """Least weight cycle pairing to 1 with `logical`, checks of column weight <= 2.

    Breadth first search on the double cover of the graph with one node per
    check and one boundary node."""
    m = len(checks)
    adj = [[] for _ in range(m + 1)]
    for q in range(n):
        ends = [i for i in range(m) if checks[i] >> q & 1]
        if len(ends) > 2 or not ends:
            raise CheckFailure("column weight is not 1 or 2")
        a, b = ends if len(ends) == 2 else (ends[0], m)
        t = logical >> q & 1
        adj[a].append((b, t))
        adj[b].append((a, t))
    best = n + 1
    for s in range(m + 1):
        dist = {(s, 0): 0}
        queue = [(s, 0)]
        for v, p in queue:
            for u, t in adj[v]:
                if (u, p ^ t) not in dist:
                    dist[(u, p ^ t)] = dist[(v, p)] + 1
                    queue.append((u, p ^ t))
        best = min(best, dist.get((s, 1), n + 1))
    return best


def chk_p3_distance(c):
    for name in sorted(c.sec("p3_codes")):
        n, hx, hz, lx, lz = c.code(name)
        want = c.sec("p3_codes")[name]["distance"]
        c.need(want == DIST[name], "declared distance of %s" % name)
        if name.startswith("surface"):
            c.need(matching_distance(n, hz, lz[0]) == want, "X distance of %s" % name)
            c.need(matching_distance(n, hx, lx[0]) == want, "Z distance of %s" % name)
        if name not in ("surface_d7",):
            low, cnt = lightest_class(hx, lx, n)
            c.need(low == want, "enumerated X distance of %s" % name)
            c.fact("P3.min_weight_logicals.%s" % name, cnt)
            if hx != hz:
                c.need(lightest_class(hz, lz, n)[0] == want, "enumerated Z distance of %s" % name)


def lightest_class(stab, logicals, n):
    """Least weight in the nonzero classes, and the number of such chains."""
    low, cnt = n + 1, 0
    for off in span(logicals)[1:]:
        for v in span(rref_rows(stab)):
            w = (v ^ off).bit_count()
            if w < low:
                low, cnt = w, 1
            elif w == low:
                cnt += 1
    return low, cnt


def rref_rows(rows):
    return [b for _, b, _ in rref(rows)]


def connected(nodes, links):
    """Connectedness of a graph given by its nodes and its list of pairs."""
    nodes = set(nodes)
    seen = {min(nodes)}
    queue = list(seen)
    near = {}
    for a, b in links:
        near.setdefault(a, []).append(b)
        near.setdefault(b, []).append(a)
    for v in queue:
        for u in near.get(v, []):
            if u not in seen:
                seen.add(u)
                queue.append(u)
    return seen == nodes


def need_disc(tri, outer):
    """Raise CheckFailure unless tri is a triangulated disc with boundary `outer`.

    Local surface conditions at every edge and vertex, connectedness and Euler
    characteristic 1 with one boundary circle characterise the disc."""
    def need(cond, msg):
        if not cond:
            raise CheckFailure(msg)
    need(all(len(set(t)) == 3 for t in tri), "a triangle is degenerate")
    need(len({frozenset(t) for t in tri}) == len(tri), "a triangle is repeated")
    star, vertices = {}, {v for t in tri for v in t}
    for i, t in enumerate(tri):
        for pair in combinations(sorted(t), 2):
            star.setdefault(pair, []).append(i)
    need(all(len(s) in (1, 2) for s in star.values()), "an edge has more than two triangles")
    rim = sorted(k for k, s in star.items() if len(s) == 1)
    need(rim == sorted(combinations(sorted(outer), 2)), "the boundary is not the outer triangle")
    need(connected(vertices, list(star)), "the complex is not connected")
    need(connected(range(len(tri)), [s for s in star.values() if len(s) == 2]),
         "the dual graph is not connected")
    for v in vertices:
        link = [tuple(u for u in t if u != v) for t in tri if v in t]
        degree = {}
        for pair in link:
            for u in pair:
                degree[u] = degree.get(u, 0) + 1
        ends = sorted(u for u, k in degree.items() if k == 1)
        need(connected(degree, link), "a vertex link is not connected")
        need(all(k in (1, 2) for k in degree.values()), "a vertex link branches")
        # connected with degrees at most two: a cycle without ends, a path with two
        need(ends == (sorted(set(outer) - {v}) if v in outer else []),
             "a vertex link is not a cycle inside or a path on the boundary")
    need(len(vertices) - len(star) + len(tri) == 1, "Euler characteristic")


def chk_p3_disc(c):
    # negative controls: complexes that the counting conditions alone would accept
    small = dual_disc(3)
    base, rim = small[3], [3, 4, 5]
    torus = [tuple(100 + (i + j) % 7 for j in t) for i in range(7) for t in ((0, 1, 3), (0, 2, 3))]
    c.need(not rejects(need_disc, base, rim), "the smallest disc is accepted")
    c.need(rejects(need_disc, base + torus, rim), "disc with a separate torus is rejected")
    c.need(rejects(need_disc, base[1:], rim), "disc with a missing triangle is rejected")
    c.need(rejects(need_disc, base + base[:1], rim), "repeated triangle is rejected")
    pinched = [tuple(0 if v == 100 else v for v in t) for t in torus]
    c.need(rejects(need_disc, base + pinched, rim), "pinched vertex is rejected")
    triangles, retained = {}, {}
    for d in (3, 5, 7):
        n, faces, colours, tri, edges = dual_disc(d)
        nf = len(faces)
        need_disc(tri, [nf, nf + 1, nf + 2])
        c.cases += 1
        shade = colours + [0, 1, 2]
        c.need(all(shade[t[k]] == k for t in tri for k in range(3)), "proper three-colouring")
        # the relation argument of Theorem 13: stars of the interior vertices
        c.need(rank2(faces) == nf and n - 2 * nf == 1, "independent stars, source dimension 1")
        triangles[nf], retained[nf] = n, len(edges[0])
        c.need(n == (3 * d * d + 1) // 4 and nf == 3 * (d * d - 1) // 8, "size of the lattice")
        c.need([colours.count(k) for k in range(3)] == [nf // 3] * 3, "colour classes")
        c.need(all(len(set(t)) == 3 for t in tri) and len(set(tri)) == n, "triangles are distinct")
        for col in range(3):
            c.need(len(edges[col]) == (n + 1) // 2, "edges avoiding a colour")
            outer = [k for k, q in edges[col].items() if len(q) == 1]
            c.need(all(len(q) in (1, 2) for q in edges[col].values()), "edge degree")
            c.need(len(outer) == 1 and min(outer[0]) >= nf, "exactly one outer edge per colour")
        ne = sum(len(e) for e in edges)
        c.need(nf + 3 - ne + n == 1, "Euler characteristic of the disc")
        c.need(c.sec("p3_restriction")["d%d" % d]["colours"] == colours, "stored colouring")
        c.fact("P3.disc.d%d" % d, "%d,%d,%d" % (nf + 3, ne, n))
        c.fact("P3.interior.d%d" % d, nf)
    c.fact("P3.triangle_formula", linear_text(triangles, "F"))
    c.fact("P3.retained_formula", linear_text(retained, "F"))


def chk_p3_restriction(c):
    dims = set()
    for d in (3, 5, 7):
        n, hx, hz, lx, lz = c.code("color_d%d" % d)
        s = c.sec("p3_restriction")["d%d" % d]
        for col in range(3):
            keys, pi1, d1, d2, keep, drop = restriction(d, col)
            st = s["maps"][col]
            c.need(st["pi1"] == pi1 and st["d1"] == d1 and st["d2"] == d2, "stored restriction")
            m = len(keys)
            c.need(all(not parity(a & b) for a in d1 for b in d2), "restricted complex")
            # degree 0 square: pi0 d1 = d1' pi1
            for q in range(n):
                syn = syndrome(hz, 1 << q)
                left = sum((syn >> f & 1) << i for i, f in enumerate(keep))
                c.need(left == syndrome(d1, pi1[q]), "chain map in degree one")
            # degree 1 square: pi1 d2 = d2' pi2
            for f, row in enumerate(hx):
                img = push(pi1, row)
                c.need(img == (d2[drop.index(f)] if f in drop else 0), "chain map in degree two")
            r1, r2 = rank2(d1), rank2(d2)
            c.need((r1, r2) == (len(d1), len(d2)) and m - r1 - r2 == 1, "homology of the target")
            dims |= {m - r1 - r2, n - rank2(hx) - rank2(hz)}
            # the all-triangles cycle, its image, and the all-edges cocycle
            every, outer = (1 << n) - 1, 1 << keys.index(max(keys))
            c.need(min(max(keys)) >= len(hx), "largest key is the outer edge")
            c.need(not syndrome(hz, every) and push(pi1, every) == outer,
                   "all triangles project to the outer edge")
            c.need(not any(parity(v) for v in d2) and parity(outer) == 1,
                   "all-edges cochain is a cocycle and pairs to 1 with the outer edge")
            img = push(pi1, lx[0])
            c.need(not syndrome(d1, img) and reduce_vec(rref(d2), img)[0] != 0,
                   "induced map on homology is an isomorphism")
            if d < 7:
                b_col, b_res = rref(hx), rref(d2)
                for z in span(kernel2(hz, n)):
                    c.need((reduce_vec(b_col, z)[0] == 0)
                           == (reduce_vec(b_res, push(pi1, z))[0] == 0),
                           "homology test in the restricted complex")
        c.fact("P3.restricted.d%d" % d, "%d,%d,%d" % (m, len(d1), len(d2)))
    c.need(len(dims) == 1, "equal homology dimensions")
    c.fact("P3.restriction_homology", dims.pop())


def chk_p3_unfolding(c):
    for d in (3, 5, 7):
        n, faces, colours, tri, edges = dual_disc(d)
        nf = len(faces)
        maps = [st["pi1"] for st in c.sec("p3_restriction")["d%d" % d]["maps"]]
        keys = [sorted(edges[k]) for k in range(3)]
        m = (n + 1) // 2
        # triple map: injective, image = chains with even degree at every vertex
        joint = [maps[0][q] | maps[1][q] << m | maps[2][q] << 2 * m for q in range(n)]
        allk = keys[0] + keys[1] + keys[2]
        inc = [sum(1 << i for i, k in enumerate(allk) if v in k) for v in range(nf + 3)]
        c.need(rank2(joint) == n, "triple restriction is injective, d=%d" % d)
        c.need(all(not syndrome(inc, j) for j in joint), "coupling relations hold")
        c.need(3 * m - rank2(inc) == n, "image is cut out by the coupling relations")
        # double map: kernel = stabilisers of the common colour
        for a in range(3):
            b, e = [k for k in range(3) if k != a]
            two = [maps[b][q] | maps[e][q] << m for q in range(n)]
            common = [f for f in range(nf) if colours[f] == a]
            c.need(rank2(two) == n - len(common), "rank of the double restriction")
            c.need(all(push(two, faces[f]) == 0 for f in common), "kernel contains stabilisers")
            c.need(rank2([faces[f] for f in common]) == len(common), "kernel dimension")
            pair = keys[b] + keys[e]
            cons = [sum(1 << i for i, k in enumerate(pair) if v in k)
                    for v in common + [nf + a]]
            c.need(all(not syndrome(cons, t) for t in two), "matching at the common colour")
            c.need(2 * m - rank2(cons) == n - len(common), "image of the double restriction")
        c.fact("P3.coupled.d%d" % d, "%d,%d,%d" % (3 * m, rank2(inc), n))


def chk_p3_systole(c):
    weights = {}
    for d in (3, 5, 7):
        cycle = set()
        nf = len(color_lattice(d)[1])
        for col in range(3):
            keys, _, d1, d2, _, _ = restriction(d, col)
            outer = [i for i, k in enumerate(keys) if min(k) >= nf]
            c.need(len(outer) == 1, "one outer edge")
            e = 1 << outer[0]
            c.need(not syndrome(d1, e) and reduce_vec(rref(d2), e)[0] != 0,
                   "the outer edge is a nontrivial cycle of weight one")
            cycle.add(lightest_class(d2, [e], len(keys))[0])
            # cocycle side: least weight of a nontrivial cocycle
            ker = kernel2(d2, len(keys))
            lead = next(v for v in ker if reduce_vec(rref(d1), v)[0])
            low = lightest_class(d1, [lead], len(keys))[0]
            c.need(low == c.sec("p3_restriction")["d%d" % d]["cosystole"], "cosystole d=%d" % d)
        c.need(cycle == {1}, "least weight of a nontrivial cycle")
        weights[d] = low
        c.fact("P3.systole.d%d" % d, cycle.pop())
        c.fact("P3.cosystole.d%d" % d, low)
    c.fact("P3.cosystole_formula", linear_text(weights, "d"))


# ================================================== certificate and documents
def frac_rows(m):
    return [[fmt(t) for t in r] for r in m]


def emit():
    """Recompute the certificate from first principles."""
    cert = {}
    cert["p1_harmonics"] = {}
    cert["p1_integral"] = {}
    for l in range(LMAX + 1):
        den, rows = orthonormal_basis(l)
        cert["p1_harmonics"][str(l)] = {"den": den, "rows": rows}
        k, ll = integral_basis(l)
        cert["p1_integral"][str(l)] = {"K": k, "L": ll}
    c = Context(cert, {})
    cert["p1_integral_D"] = {str(l): [[poly_list(p) for p in r] for r in c.dint(l)]
                             for l in range(LMAX + 1)}
    cert["p1_generators"] = {str(l): [frac_rows(m) for m in c.generators(l)]
                             for l in range(LMAX + 1)}
    a = taylor_coeffs(12)
    cert["p1_charts"] = {"taylor": [fmt(t) for t in a], "pade": {}}
    for m in (1, 2):
        p, q = pade(a, m)
        err = sum(q[j] * a[2 * m + 1 - j] for j in range(m + 1))
        cert["p1_charts"]["pade"][str(m)] = {"p": [fmt(t) for t in p], "q": [fmt(t) for t in q],
                                             "error": fmt(err)}
    cert["p1_cg"] = {}
    for (x, y, L) in cg_triples():
        fl, wl, _ = c.forms(L)
        m = make_cg(c.forms(x)[0], c.forms(y)[0], fl, wl, x + y - L)
        nb = 2 * y + 1
        cert["p1_cg"]["%d,%d,%d" % (x, y, L)] = {
            "norm": dot(m[0], m[0]),
            "entries": [[r, i // nb, i % nb, v] for r, row in enumerate(m)
                        for i, v in enumerate(row) if v]}
    cert["p2_templates"] = {}
    order = sorted(ODD_TRIPLES, key=lambda t: (sum(t), t))
    cert["p2_ladder"] = {}
    for name, x in templates().items():
        s = {"points": [list(p) for p in x], "symmetry": list(isometries(x)),
             "shells": sorted({dot(p, p) for p in x})}
        if name in LADDER:
            t, ch = LADDER[name]
            s["triple"], s["channels"] = list(t), list(ch)
            s["value"] = triple(*[multipole(x, l, a) for l, a in zip(t, ch)])[0]
            cert["p2_ladder"][name] = {"first": list(t), "vanishing": [
                list(u) for u in order if sum(u) < sum(t)]}
        cert["p2_templates"][name] = s
    e1, e2, e3 = (1, 0, 0), (0, 1, 0), (0, 0, 1)

    def pw(x, l):
        return fpow(linear_form(x), l)
    s1, s2, s3 = (1, 2, 0), (1, 1, 0), (0, 1, 1)
    d = det3(s1, s2, s3)
    xy, xz, yz = dot(s1, s2), dot(s1, s3), dot(s2, s3)
    yy, zz = dot(s2, s2), dot(s3, s3)
    cert["p2_kernels"] = {
        "111": triple(pw(e1, 1), pw(e2, 1), pw(e3, 1))[0],
        "122": triple(pw(s1, 1), pw(s2, 2), pw(s3, 2))[0] // (d * yz),
        "223": triple(pw(s1, 2), pw(s2, 2), pw(s3, 3))[0] // (d * (5 * xz * yz - xy * zz)),
        "234": triple(pw(s1, 2), pw(s2, 3), pw(s3, 4))[0]
        // (d * (7 * xz * yz * yz - 2 * xy * yz * zz - xz * yy * zz))}
    x, y, z, w = 1, 2, 3, 2
    van = (x * x - y * y) * (y * y - z * z) * (z * z - x * x) * x * y * z
    orb = d2_orbit(x, y, z)
    m2, m3 = multipole(orb, 2), multipole(orb, 3)
    quart = 2 * (x ** 4 + y ** 4 + z ** 4) - 6 * (x * x * y * y + y * y * z * z + z * z * x * x)
    tm = cert["p2_templates"]
    cert["p2_closed_forms"] = {
        "disphenoid_234": tm["T4_disphenoid_D2"]["value"] // van,
        "six_atom_223": tm["T3_six_atom_D2"]["value"]
        // (x * y * z * w * w * (w * w - 14) * (y * y - z * z)),
        "twelve_atom_346": tm["T5_twelve_atom_T"]["value"] // (van * quart),
        "disphenoid_2223": triple(m2, transvectant(m2, m2, 2), m3)[0] // van}
    wit = [(1, 0, 0), (0, 2, 0), (0, 0, 1), (1, 1, 2)]
    free, cen = invariant_counts(False, DEGREE_TOP), invariant_counts(True, DEGREE_TOP)
    cert["p2_min_degree"] = {
        "uncentred": free, "centred": cen,
        "empty_uncentred": [g for g in range(1, DEGREE_TOP + 1, 2) if not any(free[1:g + 1:2])],
        "empty_centred": [g for g in range(1, DEGREE_TOP + 1, 2) if not any(cen[1:g + 1:2])],
        "witness_uncentred": [list(p) for p in wit],
        "value_uncentred": triple(multipole(wit, 1), multipole(wit, 2), multipole(wit, 2, 1))[0]}
    cert["p3_codes"], cert["p3_witnesses"] = {}, {}
    for name, (n, hx, hz) in codes().items():
        lx, lz = logical_basis(hx, hz, n)
        rx, rz = rank2(hx), rank2(hz)
        cert["p3_codes"][name] = {"n": n, "k": n - rx - rz, "distance": DIST[name], "HX": hx,
                                  "HZ": hz, "LX": lx, "LZ": lz, "rank_HX": rx, "rank_HZ": rz}
        e1 = 1 << (n // 2)
        z = hx[0] ^ hx[-1] ^ hx[len(hx) // 2]
        cert["p3_witnesses"][name] = {"e1": e1, "e2": e1 ^ z, "e3": e1 ^ z ^ lx[0],
                                      "stabilizer": reduce_vec(rref(hx), z)[1],
                                      "pairing": syndrome(lz, z ^ lx[0])}
    cert["p3_restriction"] = {}
    for dd in (3, 5, 7):
        maps = []
        for col in range(3):
            _, pi1, d1, d2, _, _ = restriction(dd, col)
            maps.append({"pi1": pi1, "d1": d1, "d2": d2})
        ker = kernel2(d2, len(set(pi1)))
        lead = next(v for v in ker if reduce_vec(rref(d1), v)[0])
        cert["p3_restriction"]["d%d" % dd] = {
            "colours": color_lattice(dd)[2], "maps": maps,
            "cosystole": min((v ^ lead).bit_count() for v in span(d1))}
    return cert


def cert_text(cert):
    """One line per second level entry, sorted, integers and strings only."""
    out = []
    for k in sorted(cert):
        inner = cert[k]
        rows = ",\n".join("  %s: %s" % (json.dumps(s), json.dumps(inner[s], sort_keys=True,
                                                                 separators=(",", ":")))
                          for s in sorted(inner))
        out.append(" %s: {\n%s\n }" % (json.dumps(k), rows))
    return "{\n" + ",\n".join(out) + "\n}\n"


def only_exact(x):
    if isinstance(x, dict):
        return all(isinstance(k, str) and only_exact(v) for k, v in x.items())
    if isinstance(x, list):
        return all(only_exact(v) for v in x)
    return type(x) is int or (type(x) is str and re.fullmatch(r"-?\d+(/\d+)?", x) is not None)


def chk_certificate_canonical(c):
    for name in sorted(c.cert):
        c.need(only_exact(c.sec(name)), "inexact value in section %s" % name)
    c.need(cert_text(c.cert) == cert_text(emit()), "certificate differs from recomputation")


FACT_LINE = re.compile(r"`(P[123]\.[A-Za-z0-9_.,]+) = ([^`]*)`")
SMALL = 20


def chk_documents(c):
    man, rep = (c.docs[n] for n in DOC_NAMES)
    for name, text, full in (("MANUSCRIPT.md", man, True), ("STUDY_REPORT.md", rep, False)):
        found = FACT_LINE.findall(text)
        for k, v in found:
            c.need(k in c.facts, "%s: unknown fact %s" % (name, k))
            c.need(c.facts[k] == v, "%s: fact %s = %s, verified value %s"
                   % (name, k, v, c.facts.get(k)))
        have = {k for k, _ in found}
        if full:
            ledger = text.split("## Appendix A. Verified facts")[-1].split("\n")
            want = ["- `%s = %s`" % kv for kv in sorted(c.facts.items())]
            c.need([t for t in ledger if t] == want, "%s: Appendix A is not the full ledger" % name)
            c.need(have == set(c.facts), "%s: missing facts %s" % (name, sorted(set(c.facts) - have)))
        c.need(len(have) >= 40, "%s: too few facts" % name)
        pool = set()
        for v in c.facts.values():
            pool |= set(re.findall(r"\d+", v))
        body = FACT_LINE.sub("", text).split("## References")[0]
        body = re.sub(r"(?s)```.*?```", "", body)
        for tok in re.findall(r"\d+", body):
            c.need(int(tok) <= SMALL or tok in pool, "%s: unverified number %s" % (name, tok))


TEXT_CHECKS = ("theorem_statements", "documents", "reviewed_text")

# Statement templates.  A line "@@ file | label" starts an entry; the entry is the
# text up to the next such line.  <<key>> is replaced by a value computed in this
# run: a fact, or a quantity of derived_values.  The result must occur in the file
# exactly once and as whole lines.
STATEMENTS = r"""
@@ MANUSCRIPT.md | overview table
| Item | Statement | Tag |
|---|---|---|
| Theorem 1 | Integral polynomial form of D^l on R^4, degree <<P1.degree_formula>>, and sharpness of the degree | `N0` |
| Theorem 2 | For every l the matrices D^l(q) have a form with entries in Q[w,x,y,z] that is orthogonal up to the factor \|q\|^(<<P1.gram_exponent>>) | `N1_prov` |
| Theorem 3 | Frame identity and uniform Jacobian identity with the constant <<P1.jacobian_formula>> | `N1_prov` |
| Theorem 4 | Exact order of the chart singularity; rational charts and series that avoid it | `N0` |
| Theorem 5 | Coupling matrices: exact equivariance on R^4 | `N0` |
| Theorem 5(c) | The norm of a coupling matrix modulo squares is an invariant; table for l <= <<P1.cg_max_degree>> | `N1_prov` |
| Theorem 6 | Parity rule and the obstruction for O(3) averages | `N0` |
| Theorem 7 | Odd triple contractions with a repeated degree vanish on one channel and on one shell; first distinct odd triple <<first_distinct>> | `N0` (the triple is in [PMOLK] and [HKL]), shell form `N1_prov` |
| Theorem 8, mechanisms | The contraction <<first.T4>> on generically <<P2.points.T4>> points with the factor abc V, <<first.T5>> on generically <<P2.points.T5>> points, and <<first.T3>> with two different second-rank tensors | `N0` [HKL] |
| Theorem 8, ladder | One ladder T1 to T5 with exact integer values and rational normalisations, and the corrected <<P2.points.T5>> point factor U - <<P2.quartic.ratio>>P in place of U - <<P2.quartic.cited_ratio>>P | `N1_prov` |
| Theorem 9 | Order against band limit for the disphenoid | `N1_prov` |
| Theorem 10 | Least degree of a nonzero permutation invariant pseudoscalar: <<P2.min_degree_uncentred>> with a fixed origin, <<P2.min_degree_centred>> with translation invariance | `N1_prov` |
| Theorem 11 | No finite band limit detects all chiral clusters | `N1_prov` |
| Theorem 12 | Homological equivalence with two-sided certificates | `N0` |
| Theorem 13 | For a triangulated disc with triangular boundary and proper three-colouring, restriction induces an isomorphism on homology | `N0` for the chain map [D], `N1_prov` for the triangular case with boundary |
| Theorem 14 | Exact sequences coupling two or three restricted codes | `N1_prov` |
| Theorem 15 | The restriction does not preserve distance: nontrivial cycles of weight <<systole>> | `N1_prov` |
@@ MANUSCRIPT.md | theorem 1
**Theorem 1.** (a) In a Z-basis of the lattice H_l(Z) of harmonic polynomials with integer coefficients, D^l(q) has entries in Z[w,x,y,z], homogeneous of degree <<P1.degree_formula>> and even in q. Hence D^l and all its derivatives are polynomials on R^4, with no denominator and no root. (b) D^l(pq) = D^l(p) D^l(q). (c) Under the parametrisation n(u,v) = (u^2-v^2, i(u^2+v^2), -2uv) of the null cone, D^l becomes the action of SU(2) on Sym^(<<P1.degree_formula>>)(C^2). (d) Every entry of D^l is harmonic on R^4. No polynomial of degree below <<P1.degree_formula>> agrees on S^3 with a nonzero entry.
@@ MANUSCRIPT.md | theorem 2
**Theorem 2.** For every l >= 0 there is a basis of H_l(Q) in which all vectors have the same Fischer norm and are pairwise orthogonal. In such a basis D^l(q) has entries in Q[w,x,y,z], and D^l(q)^T D^l(q) = |q|^(<<P1.gram_exponent>>) I.
@@ MANUSCRIPT.md | theorem 3
**Theorem 3.** Let e_0 = 1 and e_1, e_2, e_3 = i, j, k, and let J_a be the matrix of f -> -((e_a x X).grad) f. Then

(a) the derivative of D^l at q = 1 is <<P1.degree_formula>> I in the direction e_0 and 2J_a in the direction e_a, with [J_1,J_2] = J_3 cyclically and J_1^2+J_2^2+J_3^2 = -l(l+1) I;

(b) for every q and every a, sum_mu (q e_a)_mu dD^l/dq_mu = D^l(q) dD^l(1)[e_a];

(c) in a basis as in Theorem 2, sum_mu (dD^l/dq_mu)^T (dD^l/dq_mu) = <<P1.jacobian_formula>> |q|^(<<P1.jacobian_exponent>>) I for l >= 1.
@@ MANUSCRIPT.md | theorem 4
**Theorem 4.** (a) (d theta/dt)^2 = 1/((3-t)(1+t)). In the parameter s = tan(theta/2) this is (1+s^2)^2/(16 s^2), with a pole of order `P1.pole_order_squared = <<P1.pole_order_squared>>`. So d theta/dt has a pole of order exactly one in s, that is, it grows like (1/2)(3-t)^(-1/2). (b) The derivative of the axis k/|k| with respect to the Rodrigues vector k = tan(theta/2) n is (I - n n^T)/|k|, again a pole of order one; and theta itself is not differentiable at R = I: along the line k = h n its one-sided derivatives at h = 0 are `P1.angle_slopes = <<P1.angle_slopes>>`. (c) The composite cos(theta(t)) has derivative (2 sin(theta))/(4 sin(theta)), which is formally 0/0 at R = I and has the constant value `P1.composite_limit = <<P1.composite_limit>>`. (d) With u = (3-t)/4 = sin^2(theta/2),

  log R = (1/2) f(u) (R - R^T),  f(u) = sum_n a_n u^n,  a_n = 4^n (n!)^2/(2n+1)!,

for theta < pi. Here f is the power series solution of 2u(1-u) f' + (1-2u) f = 1, with coefficients `P1.taylor = <<P1.taylor>>` and so on, and for 0 <= u < 1 the error after the term N lies between 0 and a_(N+1) u^(N+1)/(1-u). (e) The Cayley chart k = vee(R - R^T)/(1 + tr R) is a rational map, regular for all theta < pi, with derivative vee(A - A^T)/4 at R = I in the direction A.
@@ MANUSCRIPT.md | theorem 5
**Theorem 5.** Let |l1-l2| <= L <= l1+l2 and k = l1+l2-L. (a) The k-th transvectant of binary forms, divided by i^k, gives a rational matrix C from V_(l1) tensor V_(l2) to V_L in the bases of Theorem 2, unique up to a rational factor. (b) As an identity of polynomials on R^4,

  C (D^(l1)(q) tensor D^(l2)(q)) = |q|^(2k) D^L(q) C.

On S^3 the factor is 1. (c) C C^T = c I with c a positive rational. The class of c modulo squares depends only on (l1,l2,L), not on the bases. The normalised coupling matrix can be chosen rational if and only if this class is 1.
@@ MANUSCRIPT.md | count of rational couplings
Exactly `P1.cg_rational_isometries = <<P1.cg_rational_isometries>>` of the `P1.cg_count = <<P1.cg_count>>` triples have class 1, that is, <<P1.cg_rational_isometries>>/<<P1.cg_count>> of the couplings have a rational normalised form and the other `P1.cg_irrational_isometries = <<P1.cg_irrational_isometries>>` do not. Examples of the class: `P1.cg_class.1,1,1 = <<P1.cg_class.1,1,1>>`, `P1.cg_class.1,1,2 = <<P1.cg_class.1,1,2>>`, `P1.cg_class.2,2,3 = <<P1.cg_class.2,2,3>>`.
@@ MANUSCRIPT.md | theorem 6
**Theorem 6.** M_(a,l)(-X) = (-1)^l M_(a,l)(X). Hence a contraction of multipoles with odd degree sum is invariant under SO(3) and changes sign under X -> -X, while all functions of the distances and all contractions with even degree sum agree on X and -X. The average over O(3) of a function that is odd under -I and invariant under SO(3) is zero. For an SO(3)-invariant polynomial homogeneous of degree D in the coordinates, the sign under X -> -X is (-1)^D. A cloud is chiral if and only if some SO(3)-invariant polynomial, symmetric in the points and homogeneous of odd degree (hence odd under inversion), is nonzero on the cloud centred at its centroid.
@@ MANUSCRIPT.md | theorem 7
**Theorem 7.** This theorem concerns contractions of exactly three multipoles (triple contractions) of degrees l1, l2, l3 with l1+l2+l3 odd. (a) If two of the degrees are equal, the triple contraction is antisymmetric in the two corresponding factors, so it vanishes when both use the same radial channel. (b) If all points of X have the same norm, every triple contraction of odd type with a repeated degree vanishes, for all choices of channels. (c) The smallest odd triple with distinct degrees satisfying the triangle inequality is <<first_distinct>>, and it is the only one with sum <<first_distinct_sum>>. Contractions of four or more multipoles are not covered, see Theorem 9.
@@ MANUSCRIPT.md | cluster table
| T1 | (1,0,0), (0,2,0), (0,0,3), (-1,-2,-3); <<P2.points.T1>> points | `P2.symmetry.T1 = <<P2.symmetry.T1>>` | `P2.first.T1 = <<P2.first.T1>>` |
| T2 | (1,0,-1), (-1,0,-1), (1,2,1), (-1,-2,1); <<P2.points.T2>> points | `P2.symmetry.T2 = <<P2.symmetry.T2>>` | `P2.first.T2 = <<P2.first.T2>>` |
| T3 | O(1,2,3) and (2,0,0), (-2,0,0); <<P2.points.T3>> points | `P2.symmetry.T3 = <<P2.symmetry.T3>>` | `P2.first.T3 = <<P2.first.T3>>` |
| T4 | O(1,2,3); <<P2.points.T4>> points | `P2.symmetry.T4 = <<P2.symmetry.T4>>` | `P2.first.T4 = <<P2.first.T4>>` |
| T5 | T(1,2,3); <<P2.points.T5>> points | `P2.symmetry.T5 = <<P2.symmetry.T5>>` | `P2.first.T5 = <<P2.first.T5>>` |
@@ MANUSCRIPT.md | theorem 8
**Theorem 8.** (a) On each cluster every contraction of three multipoles with a smaller odd degree sum vanishes, for all radial channels, and the listed one does not vanish for suitable channels. (b) For all real a, b, c, d, with V = (a^2-b^2)(b^2-c^2)(c^2-a^2), U = a^4+b^4+c^4 and P = a^2b^2+b^2c^2+c^2a^2:

* on O(a,b,c), generically <<P2.points.T4>> points: I_<<P2.first.T4>> = C1 abc V, `P2.closed.disphenoid_234 = <<P2.closed.disphenoid_234>>`;
* on O(a,b,c) with (d,0,0), (-d,0,0), generically <<P2.points.T3>> points, channels (0,1,0): I_<<P2.first.T3>> = C2 abc d^2 (d^2-a^2-b^2-c^2)(b^2-c^2), `P2.closed.six_atom_223 = <<P2.closed.six_atom_223>>`;
* on T(a,b,c), generically <<P2.points.T5>> points: I_<<P2.first.T5>> = C3 abc V (<<quartic_u>>U - <<quartic_p>>P) = <<quartic_u>> C3 abc V (U - <<P2.quartic.ratio>>P), `P2.closed.twelve_atom_346 = <<P2.closed.twelve_atom_346>>`.

In (b) every multipole is a sum over the points as they are listed: the four points displayed in the definition of O, these four and the axial pair, and the lists of O(a,b,c), O(b,c,a) and O(c,a,b) one after the other. Points that coincide count with multiplicity, and in this sense the identities hold for all real parameters. The numbers <<P2.points.T4>>, <<P2.points.T3>> and <<P2.points.T5>> count distinct points for generic parameters only: O(1,0,0) has `P2.distinct.O.1,0,0 = <<P2.distinct.O.1,0,0>>` distinct points, O(1,2,3) with the axial pair at d = 0 has `P2.distinct.axial.1,2,3,0 = <<P2.distinct.axial.1,2,3,0>>`, and T(1,1,1) has `P2.distinct.T.1,1,1 = <<P2.distinct.T.1,1,1>>`.

(c) A disphenoid O(a,b,c) with four distinct points not in a plane is chiral if and only if I_<<P2.first.T4>> is nonzero on it.
@@ MANUSCRIPT.md | theorem 8, correction of the cited factor
*Correction of a published factor.* Equation 16 of [HKL], in arXiv version 2, prints the quartic factor of I_<<P2.first.T5>> on T(a,b,c) as U - <<P2.quartic.cited_ratio>>P. The exact factor is U - <<P2.quartic.ratio>>P. At (1,2,3) and (1,2,4) the factor U - <<P2.quartic.ratio>>P has the values `P2.quartic.at_123 = <<P2.quartic.at_123>>` and `P2.quartic.at_124 = <<P2.quartic.at_124>>`, while U - <<P2.quartic.cited_ratio>>P has the values `P2.quartic.cited_at_123 = <<P2.quartic.cited_at_123>>` and `P2.quartic.cited_at_124 = <<P2.quartic.cited_at_124>>`. The two pairs are not proportional, so this is an algebraic correction and not a change of normalisation: the values of I_<<P2.first.T5>>/(abc V) computed directly on the two clouds of <<P2.points.T5>> points agree with U - <<P2.quartic.ratio>>P up to one constant, and with U - <<P2.quartic.cited_ratio>>P for no constant.
@@ MANUSCRIPT.md | seven rotations
All values were found unchanged under seven rational rotations, whose reduced common denominators are `P2.rotation_denominators = <<P2.rotation_denominators>>`.
@@ MANUSCRIPT.md | theorem 9
**Theorem 9.** On O(a,b,c), I_223(M_2, (M_2,M_2)_2, M_3) = C4 abc V with `P2.closed.disphenoid_2223 = <<P2.closed.disphenoid_2223>>`, where (M_2,M_2)_2 is the second transvectant. So an invariant of order four with degrees at most 3 separates the chiral disphenoids. No invariant of any order built from multipoles of degree at most 2 does.
@@ MANUSCRIPT.md | theorem 10
**Theorem 10.** Let p be a polynomial in the coordinates of n points in R^3, invariant under SO(3) and under permutations of the points, and odd under X -> -X. (a) Let SO(3) act about a fixed origin and assume no translation invariance. If p is not zero then its degree is at least <<P2.min_degree_uncentred>>. (b) If p is also invariant under translations and not zero, its degree is at least <<P2.min_degree_centred>>. Both bounds are attained for n = <<P2.attaining_points>>.
@@ MANUSCRIPT.md | theorem 10, degrees inspected
The first nonzero odd entries are at `P2.min_degree_uncentred = <<P2.min_degree_uncentred>>` and `P2.min_degree_centred = <<P2.min_degree_centred>>`. The smaller odd degrees, each inspected separately and each of dimension 0, are `P2.empty_odd_degrees_uncentred = <<P2.empty_odd_degrees_uncentred>>` for all clouds and `P2.empty_odd_degrees_centred = <<P2.empty_odd_degrees_centred>>` for centred clouds.
@@ MANUSCRIPT.md | theorem 11
**Theorem 11.** For every B there is a finite chiral cloud on the unit sphere with centroid 0 for which all multipoles M_(a,l) with 1 <= l <= B vanish. So no family of permutation invariant functions of the multipoles of degree at most B separates every chiral cloud from its mirror image.
@@ MANUSCRIPT.md | theorem 12
**Theorem 12.** Let H_Z e1 = H_Z e2 and z = e1 + e2. The following are equivalent: (i) [z] = 0 in H_1; (ii) L_Z z = 0; (iii) there is c with c H_X = z. Exactly one of two types of certificate exists: either an exact cycle certificate, that is a vector c as in (iii), or a cocycle obstruction, that is a row of L_Z with product 1 with z. The type is unique, the witness need not be: several vectors c occur when the rows of H_X are dependent, and several rows of L_Z may have product 1 with z when k > 1. If the rows of H_X are independent, c is unique.
@@ MANUSCRIPT.md | theorem 13
**Theorem 13.** Let K be a triangulated disc whose boundary is a triangle v_0 v_1 v_2 and whose vertices are properly coloured with three colours, and let F be the number of its interior vertices. Then K has T = <<P3.triangle_formula>> triangles and, for each colour c, (T+1)/2 = <<P3.retained_formula>> edges without colour c. Both H_1(colour code) and H_1(S_c) have dimension <<P3.restriction_homology>>, and pi_c is a chain map that induces an isomorphism H_1(colour code) -> H_1(S_c). Hence two chains with equal syndrome are homologous in the colour code if and only if their images are homologous in S_c, for any one colour c.
@@ MANUSCRIPT.md | theorem 14
**Theorem 14.** (a) The joint map (pi_0, pi_1, pi_2) is injective on C_1. Its image is the set of triples (x_0,x_1,x_2) such that at every vertex of K, outer vertices included, the total number of edges is even. (b) Let a be a colour and b, c the others. The joint map (pi_b, pi_c) has kernel spanned by the F_a faces of colour a, and

  0 -> F2^(F_a) -> C_1(colour) -> C_1(S_b) (+) C_1(S_c) -> F2^(F_a + 1) -> 0

is exact, where (+) is the direct sum and the last map compares the degrees of the two chains at the interior vertices of colour a and at v_a.
@@ MANUSCRIPT.md | theorem 15
**Theorem 15.** For d = 3, 5, 7 and every colour c, the complex S_c has a nontrivial cycle of weight <<systole>>, the outer edge without colour c: `P3.systole.d3 = <<P3.systole.d3>>`, `P3.systole.d5 = <<P3.systole.d5>>`, `P3.systole.d7 = <<P3.systole.d7>>`. The least weight of a nontrivial cocycle is <<P3.cosystole_formula>> at these three distances, that is <<P3.cosystole.d3>>, <<P3.cosystole.d5>>, <<P3.cosystole.d7>>: `P3.cosystole.d3 = <<P3.cosystole.d3>>`, `P3.cosystole.d5 = <<P3.cosystole.d5>>`, `P3.cosystole.d7 = <<P3.cosystole.d7>>`.
@@ STUDY_REPORT.md | theorem table
| 1 | D^l(q) has a form over Z[w,x,y,z], homogeneous of degree <<P1.degree_formula>>, multiplicative, harmonic on R^4; the degree is minimal on S^3 | `N0` |
| 2 | For every l there is a rational basis with D^l(q)^T D^l(q) = \|q\|^(<<P1.gram_exponent>>) I and entries in Q[w,x,y,z]; no square roots at all | `N1_prov` |
| 3 | Derivative at 1 is (<<P1.degree_formula>> I, 2J_1, 2J_2, 2J_3); the sum of squares of the partial derivatives is <<P1.jacobian_formula>>\|q\|^(<<P1.jacobian_exponent>>) I | `N1_prov` |
| 4 | The angle has derivative of pole order one at R = I; log R = f(u)(R-R^T)/2 with rational series f; the Cayley chart is rational and regular at I | `N0` |
| 5 | C(D tensor D) = \|q\|^(2(l1+l2-L)) D C with rational C; the norm of C modulo squares is an invariant; <<P1.cg_rational_isometries>>/<<P1.cg_count>> couplings have a rational normalised form | `N0`, (c) `N1_prov` |
| 6 | Multipole parity (-1)^l; distances and even contractions agree on X and -X; odd contractions change sign; chirality is detected by invariants that are homogeneous of odd degree | `N0` |
| 7 | Odd triple contractions with a repeated degree vanish on one channel and on one shell; <<first_distinct>> is the first distinct odd triple | `N0`, shell form `N1_prov` |
| 8 | Mechanisms <<first.T4>> on generically <<P2.points.T4>> points, <<first.T5>> on generically <<P2.points.T5>> points, and <<first.T3>> with two second-rank tensors [HKL] | `N0` |
| 8 | Clusters whose first nonzero odd triple is <<first.T1>>, <<first.T2>>, <<first.T3>>, <<first.T4>>, <<first.T5>>, with one exact normalisation, integer closed forms, and the corrected factor U - <<P2.quartic.ratio>>P | `N1_prov` |
| 9 | Disphenoids: order 3 needs degree 4, order 4 needs only degree 3, degree 2 never suffices | `N1_prov` |
| 10 | Least degree of a nonzero permutation invariant pseudoscalar is <<P2.min_degree_uncentred>> with a fixed origin, and <<P2.min_degree_centred>> if also translation invariant; both attained by <<P2.attaining_points>> points | `N1_prov` |
| 11 | No finite band limit detects all chiral clouds | `N1_prov` |
| 12 | Equal syndromes: homologous iff L_Z(e1+e2) = 0 iff e1+e2 = c H_X; exactly one type of certificate exists, possibly with several witnesses | `N0` |
| 13 | For every properly 3-coloured triangulated disc with triangular boundary, each restriction is a chain map and an isomorphism on H_1, both of dimension <<P3.restriction_homology>> | `N0` / `N1_prov` |
| 14 | Exact sequences: colour code = two (or three) restricted codes with matching conditions | `N1_prov` |
| 15 | Restricted complexes have a nontrivial cycle of weight <<systole>> for d = 3, 5, 7; least cocycle weights <<P3.cosystole.d3>>, <<P3.cosystole.d5>>, <<P3.cosystole.d7>> | `N1_prov` |
@@ STUDY_REPORT.md | Jacobian constants
* Jacobian constants <<P1.jacobian_formula>>: `P1.jacobian_square.l1 = <<P1.jacobian_square.l1>>`, `P1.jacobian_square.l2 = <<P1.jacobian_square.l2>>`, `P1.jacobian_square.l3 = <<P1.jacobian_square.l3>>`, `P1.jacobian_square.l4 = <<P1.jacobian_square.l4>>`.
@@ STUDY_REPORT.md | quartic factor
* Twelve point factor. With U = a^4+b^4+c^4, P = a^2b^2+b^2c^2+c^2a^2 and V = (a^2-b^2)(b^2-c^2)(c^2-a^2), on T(a,b,c), generically <<P2.points.T5>> points and counted with multiplicity, the contraction I_<<P2.first.T5>> is a constant times abc V (U - <<P2.quartic.ratio>>P). Equation 16 of [HKL] prints U - <<P2.quartic.cited_ratio>>P. At (1,2,3) and (1,2,4) the exact factor is `P2.quartic.at_123 = <<P2.quartic.at_123>>`, `P2.quartic.at_124 = <<P2.quartic.at_124>>` and the printed one is `P2.quartic.cited_at_123 = <<P2.quartic.cited_at_123>>`, `P2.quartic.cited_at_124 = <<P2.quartic.cited_at_124>>`. These pairs are not proportional, so the difference is an algebraic correction and not a normalisation.
@@ STUDY_REPORT.md | correction of the quartic factor
* The quartic factor on twelve points is U - <<P2.quartic.ratio>>P, not U - <<P2.quartic.cited_ratio>>P as printed in equation 16 of [HKL].
@@ STUDY_REPORT.md | least odd degrees
* Least odd degrees: `P2.min_degree_uncentred = <<P2.min_degree_uncentred>>` with a fixed origin, `P2.min_degree_centred = <<P2.min_degree_centred>>` with translation invariance. The smaller odd degrees `P2.empty_odd_degrees_uncentred = <<P2.empty_odd_degrees_uncentred>>` and `P2.empty_odd_degrees_centred = <<P2.empty_odd_degrees_centred>>` were each inspected and have dimension 0.
@@ STUDY_REPORT.md | theorem 13 summary
* Theorem 13 in general. If K has F interior vertices then it has T = <<P3.triangle_formula>> triangles, and (T+1)/2 = <<P3.retained_formula>> edges avoid a given colour. Propagating a relation through the connected dual graph, from the zero values at the outer vertices, shows that the F interior stars are independent, so the source H_1 has dimension T - 2F = <<P3.restriction_homology>>. The same propagation shows that the F rows of the target boundary maps are independent, so the target H_1 has dimension (F+1) - F = <<P3.restriction_homology>>. The all-triangles cycle projects to the single outer edge, which pairs to 1 with the all-edges cocycle, so the induced map is an isomorphism. This argument does not use the tables for d = 3, 5, 7.
@@ STUDY_REPORT.md | restricted weights
* Restricted complexes (edges, 0-cells, 2-cells): `P3.restricted.d3 = <<P3.restricted.d3>>`, `P3.restricted.d5 = <<P3.restricted.d5>>`, `P3.restricted.d7 = <<P3.restricted.d7>>`. Least cycle weight <<systole>>: `P3.systole.d3 = <<P3.systole.d3>>`, `P3.systole.d5 = <<P3.systole.d5>>`, `P3.systole.d7 = <<P3.systole.d7>>`. Least cocycle weight <<P3.cosystole_formula>>, verified only at d = 3, 5, 7: `P3.cosystole.d3 = <<P3.cosystole.d3>>`, `P3.cosystole.d5 = <<P3.cosystole.d5>>`, `P3.cosystole.d7 = <<P3.cosystole.d7>>`.
"""


def derived_values(facts):
    """Values used in the templates that are read off from several facts."""
    def spread(t):
        return "(%s)" % ",".join(t)
    out = {"first.T%d" % i: spread(facts["P2.first.T%d" % i]) for i in range(1, 6)}
    out["first_distinct"] = spread(facts["P2.first_distinct"])
    out["first_distinct_sum"] = str(sum(int(t) for t in facts["P2.first_distinct"]))
    weights = {facts["P3.systole.d%d" % d] for d in (3, 5, 7)}
    if len(weights) != 1:
        raise CheckFailure("the least cycle weight depends on the distance")
    out["systole"] = weights.pop()
    cu, cp = facts["P2.quartic.coefficients"].split(",")
    if not cu.isdigit() or not re.fullmatch(r"-\d+", cp):
        raise CheckFailure("sign pattern of the quartic factor")
    out["quartic_u"], out["quartic_p"] = cu, cp[1:]
    return out


def rendered_statements(facts):
    """List of (file, label, text) with all computed values filled in."""
    values = dict(facts)
    values.update(derived_values(facts))
    out = []
    for block in STATEMENTS.split("\n@@ ")[1:]:
        head, body = block.split("\n", 1)
        doc, label = head.split(" | ", 1)
        out.append((doc, label, re.sub(r"<<([^<>]+)>>", lambda m: values[m.group(1)],
                                       body.strip("\n"))))
    return out


def chk_theorem_statements(c):
    items = rendered_statements(c.facts)
    for doc, label, text in items:
        c.need(("\n" + c.docs[doc] + "\n").count("\n" + text + "\n") == 1,
               "%s: %s differs from the verified statement" % (doc, label))
    # no theorem is missing from the templates, and none is stated twice
    for k in range(1, 16):
        head = "**Theorem %d.**" % k
        c.need(sum(text.startswith(head) for _, _, text in items) == 1, "template of theorem %d" % k)
        c.need(c.docs["MANUSCRIPT.md"].count(head) == 1, "theorem %d is stated once" % k)
    c.need(c.docs["MANUSCRIPT.md"].count("**Theorem ") == 15, "number of theorems")
    # the overview has no row outside its template
    overview = next(text for _, label, text in items if label == "overview table")
    c.need(overview.count("\n| Theorem ") == 17
           and ("\n" + c.docs["MANUSCRIPT.md"]).count("\n| Theorem ") == 17, "overview rows")


# First 16 hexadecimal digits of the SHA-256 digest of every section, in order.
# This detects a change of any wording, number or sign that is not covered by a
# template.  It records that the text is the reviewed one, not that it is true.
REVIEWED = {
    "MANUSCRIPT.md": (
        "6f3046173f2d9f3d", "5853639c60e96188", "9ac5f126d00bddcd", "f0071d668599cd32",
        "c5efbd46b8de3cbb", "445e306f56b6c652", "4ebd8691be271216", "599963a91a6fdd40",
        "d60a8f7fbcd8f63e", "ac13b3311ae5ee0a", "e04c5368e1f88b42", "9b299954ab741197",
        "be29ecc616c7f316", "a933c025eac0a821", "3e033fcc3114e425", "d9fe6281a4460844",
        "097cba88afa027b4",
    ),
    "STUDY_REPORT.md": (
        "5de68f3442792ade", "a05c0136acbc47b0", "8b992d098c41a810", "d8d9e40068604795",
        "c94a4893aa38a483", "bc7cdb945685f0ff", "39faf94598d525b4",
    ),
}


def sections(text):
    """Split a document at its headings; every character belongs to one section."""
    return [t for t in re.split(r"(?m)^(?=#{1,3} )", text) if t]


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()[:16]


def chk_reviewed_text(c):
    for doc in DOC_NAMES:
        parts = sections(c.docs[doc])
        c.need("".join(parts) == c.docs[doc], "sections cover %s" % doc)
        for part, want in zip(parts, REVIEWED[doc]):
            c.need(digest(part) == want, "%s: section '%s' is not the reviewed text"
                   % (doc, part.split("\n")[0].strip("# ")[:50]))
        c.need(len(parts) == len(REVIEWED[doc]), "%s: number of sections" % doc)


CHECKS = [
    ("p1_harmonic_basis", chk_p1_harmonic_basis),
    ("p1_square_class", chk_p1_square_class),
    ("p1_integral_form", chk_p1_integral_form),
    ("p1_polynomial_lift", chk_p1_polynomial_lift),
    ("p1_orthogonality", chk_p1_orthogonality),
    ("p1_homomorphism", chk_p1_homomorphism),
    ("p1_degree_sharp", chk_p1_degree_sharp),
    ("p1_jacobian", chk_p1_jacobian),
    ("p1_chart_blowup", chk_p1_chart_blowup),
    ("p1_chart_series", chk_p1_chart_series),
    ("p1_rational_charts", chk_p1_rational_charts),
    ("p1_cg_equivariance", chk_p1_cg_equivariance),
    ("p1_cg_racah", chk_p1_cg_racah),
    ("p1_cg_completeness", chk_p1_cg_completeness),
    ("p2_templates", chk_p2_templates),
    ("p2_parity", chk_p2_parity),
    ("p2_vector_forms", chk_p2_vector_forms),
    ("p2_rotation", chk_p2_rotation),
    ("p2_pseudoscalars", chk_p2_pseudoscalars),
    ("p2_antisymmetry", chk_p2_antisymmetry),
    ("p2_ladder", chk_p2_ladder),
    ("p2_closed_forms", chk_p2_closed_forms),
    ("p2_quartic", chk_p2_quartic),
    ("p2_band_limit", chk_p2_band_limit),
    ("p2_min_degree", chk_p2_min_degree),
    ("p2_controls", chk_p2_controls),
    ("p3_complexes", chk_p3_complexes),
    ("p3_logicals", chk_p3_logicals),
    ("p3_equivalence", chk_p3_equivalence),
    ("p3_exhaustive", chk_p3_exhaustive),
    ("p3_structured", chk_p3_structured),
    ("p3_witness", chk_p3_witness),
    ("p3_distance", chk_p3_distance),
    ("p3_disc", chk_p3_disc),
    ("p3_restriction", chk_p3_restriction),
    ("p3_unfolding", chk_p3_unfolding),
    ("p3_systole", chk_p3_systole),
    ("certificate_canonical", chk_certificate_canonical),
    ("theorem_statements", chk_theorem_statements),
    ("documents", chk_documents),
    ("reviewed_text", chk_reviewed_text),
]


def run(cert, docs, only=None, facts=None):
    """Run the checks in order, stopping at the first failure.

    A false mathematical condition gives status FAIL; any other exception
    gives status ERROR, so that the two can never be confused."""
    c = Context(cert, docs, facts)
    res = {"status": "PASS", "first_failure": None, "detail": "", "checks": {}, "deps": {}}
    for name, fn in CHECKS:
        if only is not None and name not in only:
            continue
        c.frames = [set()]
        c.cases = 0
        try:
            fn(c)
        except CheckFailure as exc:
            res.update(status="FAIL", first_failure=name, detail=str(exc))
            break
        except Exception as exc:
            res.update(status="ERROR", first_failure=name,
                       detail="%s: %s" % (type(exc).__name__, exc))
            break
        res["checks"][name] = c.cases
        res["deps"][name] = sorted(c.frames[0])
    res["facts"] = c.facts
    return res


def load():
    cert = json.loads(HERE.joinpath(CERT_NAME).read_text())
    docs = {n: HERE.joinpath(n).read_text() for n in DOC_NAMES}
    return cert, docs


def main(argv):
    if argv not in ([], ["--json"], ["--facts"], ["--emit"]):
        sys.stdout.write("usage: verify_spin3_homology.py [--json | --facts | --emit]\n")
        return 2
    if argv == ["--emit"]:
        sys.stdout.write(cert_text(emit()))
        return 0
    try:
        cert, docs = load()
    except (OSError, ValueError) as exc:
        sys.stdout.write("RESULT ERROR: cannot read the inputs (%s)\n" % type(exc).__name__)
        return 1
    if argv == ["--facts"]:
        res = run(cert, docs, only={n for n, _ in CHECKS} - set(TEXT_CHECKS))
        sys.stdout.write("".join("- `%s = %s`\n" % kv for kv in sorted(res["facts"].items())))
        return 0 if res["status"] == "PASS" else 1
    res = run(cert, docs)
    ok = res["status"] == "PASS"
    if argv == ["--json"]:
        out = {k: res[k] for k in ("status", "first_failure", "detail", "checks")}
        out["cases"] = sum(res["checks"].values())
        out["facts"] = len(res["facts"])
        sys.stdout.write(json.dumps(out, sort_keys=True, indent=1) + "\n")
        return 0 if ok else 1
    for name, n in res["checks"].items():
        sys.stdout.write("PASS %-24s %8d cases\n" % (name, n))
    if not ok:
        sys.stdout.write("%s %s: %s\n" % (res["status"], res["first_failure"], res["detail"]))
    sys.stdout.write("RESULT %s: %d checks, %d cases, %d facts\n" % (
        res["status"], len(res["checks"]), sum(res["checks"].values()), len(res["facts"])))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
