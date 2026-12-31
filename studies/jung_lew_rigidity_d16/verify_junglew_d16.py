#!/usr/bin/env python3
"""verify_junglew_d16.py -- exact, float-free verification of the Jung-Lew
multipartite rigidity classification through dimension 16 and the all-dimension
triple theorem.

Stdlib only. Integer and Fraction arithmetic only. No bare asserts: every
check goes through check(); any failure prints FAIL and ends with exit 1.

Usage: python3 verify_junglew_d16.py [--check | --write] [--dmax D]

  default   same as --check
  --check   compare the on-disk certificate with the recomputed record.
            This mode is read-only and rejects invalid certificates.
  --write   the same, then write the certificate file (only when every
            check passed); the only mode that ever writes
  --dmax D  run the classification window only through dimension D
            (2 <= D <= 16); smaller values are read-only diagnostic runs
            and cannot be combined with --check or --write

Any other argument is refused with exit status 2.

Machine-checked claims (hand proofs in STUDY_REPORT.md):
  [P] The witness prime 8191 is prime (trial division).
  [T] All-dimension triple theorem, symbolic: with l = x+y-t+h,
      T(l) - (l-x)(l-y) + C(h,2) = T(x)+T(y)-T(t)+h*t as an exact polynomial
      identity, and h*t = 0 on every integer parameter tuple with
      2 <= a,b,c <= m <= 20 (generic three-subspace case analysis), so the
      generic three-space relation dimension is sum T(z_ij) - T(t_ijk).
  [F] Infinite family (9j-1, 6^j) at d = 6j-2, m = 9j: symbolic Maxwell
      surplus 3j-1 and star excess exactly 1; integer re-check of all four
      tests for j = 3..40; exact Gale rank witness at j = 3.
  [G] Primal <-> Gale identity rank R = dN - C(d+1,2) - c + rank Gale,
      exact over Q on sample frameworks (non-degeneracy checked).
  [B] Boundary examples with exact deficiencies, each confirmed by an
      exact-over-Q Gale rank witness, a modular witness, the star arithmetic,
      and a direct all-subsets subspace computation of the general
      dimension formula max_I (dim W_I - sum a_i):
      (10,6,4) d=8, (12,6,5) d=9, (17,7,4,4) d=13, (17,8,6,5) d=16,
      (26,6,6,6) d=16.
  [W] Full classification for every reduced dimension 2 <= d <= D: the
      finite window enumeration decides every Maxwell-passing tuple by a
      proved shortcut (deletion, merge, two/three-part rule) or an explicit
      Gale rank witness; flexible tuples are exactly the pair failures plus
      the triple/star exceptions. Counts cross-checked against an independent
      generating-function enumeration; per-dimension exception digests and
      the full table match the recorded values.
  [X] Named obstructions: unique d<=8 exception (10,6,4); the four d=9
      exceptions; (17,7,4,4) at d=13 and (17,8,6,5) at d=16; singleton
      inheritance K_{10,6,4,1} at d=9; Maxwell-tight boundary tuples.
"""
import hashlib
import json
import stat
import sys
from fractions import Fraction as F
from functools import cache
from itertools import combinations as choose
from math import isqrt
from pathlib import Path

PRIME = 8191
FAILS = []
NCHECK = [0]

CERT_NAME = "junglew_d16_certificates.json"
CERT_FORMAT = "junglew-d16-classification-v1"
USAGE = ("usage: python3 verify_junglew_d16.py "
         "[--check | --write] [--dmax D]")


def check(cond, msg):
    NCHECK[0] += 1
    if not cond:
        FAILS.append(msg)
        print("FAIL:", msg)


def cert_path():
    return Path(__file__).resolve().with_name(CERT_NAME)


def parse_cli(argv):
    """Strict command line: returns (mode, dmax) or None to refuse."""
    mode = "run"
    dmax = 16
    seen_dmax = False
    i = 0
    while i < len(argv):
        arg = argv[i]
        if arg in ("--check", "--write"):
            if mode != "run":
                return None
            mode = arg[2:]
        elif arg == "--dmax":
            if seen_dmax:
                return None
            seen_dmax = True
            i += 1
            if i >= len(argv):
                return None
            text = argv[i]
            if len(text) not in (1, 2) or not all("0" <= ch <= "9" for ch in text):
                return None
            dmax = int(text)
            if dmax < 2 or dmax > 16:
                return None
        else:
            return None
        i += 1
    if mode != "run" and dmax != 16:
        return None
    return ("check" if mode == "run" and dmax == 16 else mode), dmax


def canonical_bytes(record):
    return (json.dumps(record, indent=1, sort_keys=True) + "\n").encode("utf-8")


def certificate_error(stored, expected):
    """Compare exact bytes, including types, keys, encoding and line endings."""
    if stored != expected:
        return "certificate mismatch or non-canonical"
    return None


def read_certificate():
    """Perform cheap structural refusals before starting the computation."""
    path = cert_path()
    if not stat.S_ISREG(path.lstat().st_mode):
        raise ValueError("certificate must be a regular file")
    stored = path.read_bytes()
    data = json.loads(stored)
    if type(data) is not dict or set(data) != {
            "format", "prime", "dmax", "table", "classification_sha256", "checks"}:
        raise ValueError("certificate keys")
    table = data["table"]
    if data["format"] != CERT_FORMAT or type(table) is not dict or set(table) != {
            str(d) for d in range(2, 17)}:
        raise ValueError("certificate format or dimensions")
    if any(type(row) is not list or len(row) != 8
           or any(type(x) is not int for x in row[:7]) or type(row[7]) is not str
           for row in table.values()):
        raise ValueError("certificate row")
    if any(type(data[key]) is not int for key in ("checks", "dmax", "prime")):
        raise ValueError("certificate integer field")
    if type(data["classification_sha256"]) is not str or canonical_bytes(data) != stored:
        raise ValueError("certificate encoding")
    return stored


def build_certificate(table, dmax):
    """Canonical certificate record of the classification run."""
    rows = {}
    for d in sorted(table):
        rows[str(d)] = list(table[d])
    digest = hashlib.sha256(repr(sorted(table.items())).encode()).hexdigest()
    return {
        "format": CERT_FORMAT,
        "prime": PRIME,
        "dmax": dmax,
        "table": rows,
        "classification_sha256": digest,
        "checks": NCHECK[0],
    }


def T(n):
    return n * (n + 1) // 2


def C2(n):
    return n * (n - 1) // 2


def det_int(tag, index, bits=2):
    """Deterministic nonnegative integer from SHA-256 (platform independent)."""
    h = hashlib.sha256(("%s:%d" % (tag, index)).encode()).digest()
    return int.from_bytes(h[:bits], "big")


# --------------------------------------------------------------- exact ranks
@cache
def lane_masks(width):
    # One 13-bit residue in each 32-bit lane. A product fits in 26 bits.
    units = int.from_bytes(b"\x01\0\0\0" * width, "little")
    return units, units * PRIME


def packed_rank(rows):
    """Exact elimination over the Mersenne prime 8191."""
    if not rows:
        return 0
    width = len(rows[0])
    units, low = lane_masks(width)
    pivots = {}
    for row in rows:
        packed = bytearray(4 * width)
        residues = [x % PRIME for x in row]
        packed[0::4] = bytes(x & 255 for x in residues)
        packed[1::4] = bytes(x >> 8 for x in residues)
        value = int.from_bytes(packed, "little")
        while value:
            shift = (value.bit_length() - 1) & -32
            pivot = value >> shift
            if shift not in pivots:
                value *= pow(pivot, -1, PRIME)
                value = (value & low) + ((value >> 13) & low)
                value = (value & low) + ((value >> 13) & units)
                pivots[shift] = value - (((value + units) >> 13) & units) * PRIME
                break
            value += (PRIME - pivot) * pivots[shift]
            value = (value & low) + ((value >> 13) & low)
            value = (value & low) + ((value >> 13) & units)
            value -= (((value + units) >> 13) & units) * PRIME
    return len(pivots)


def rank_mod(rows, p):
    """Rank over GF(p) by pivot-dict elimination (integers only)."""
    if p == PRIME:
        return packed_rank(rows)
    base = {}
    for r in rows:
        v = [x % p for x in r]
        for i in range(len(v)):
            a = v[i]
            if not a:
                continue
            if i not in base:
                q = pow(a, p - 2, p)
                base[i] = [(x * q) % p for x in v[i:]]
                break
            brow = base[i]
            for j in range(i, len(v)):
                v[j] = (v[j] - a * brow[j - i]) % p
    return len(base)


def rank_q(rows):
    """Exact rank over Q with Fractions (Gauss elimination)."""
    rows = [[F(x) for x in r] for r in rows if any(r)]
    if not rows:
        return 0
    nc = len(rows[0])
    rk = 0
    for col in range(nc):
        piv = -1
        for i in range(rk, len(rows)):
            if rows[i][col] != 0:
                piv = i
                break
        if piv < 0:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        pivot = rows[rk][col]
        inv = F(pivot.denominator, pivot.numerator)
        rows[rk] = [x * inv for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][col] != 0:
                f = rows[i][col]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[rk])]
        rk += 1
        if rk == len(rows):
            break
    return rk


def nullspace_q(mat, ncols):
    """Exact basis of {x : mat x = 0} over Q."""
    rows = [[F(x) for x in r] for r in mat]
    pivcols = []
    rk = 0
    for col in range(ncols):
        piv = -1
        for i in range(rk, len(rows)):
            if rows[i][col] != 0:
                piv = i
                break
        if piv < 0:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        pivot = rows[rk][col]
        inv = F(pivot.denominator, pivot.numerator)
        rows[rk] = [x * inv for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][col] != 0:
                f = rows[i][col]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[rk])]
        pivcols.append(col)
        rk += 1
    free = [c for c in range(ncols) if c not in pivcols]
    basis = []
    for fc in free:
        v = [F(0)] * ncols
        v[fc] = F(1)
        for i, pc in enumerate(pivcols):
            v[pc] = -rows[i][fc]
        basis.append(v)
    return basis


# --------------------------------------------------------------- polynomials
class Poly:
    """Sparse multivariate polynomial, Fraction coefficients.

    A monomial is a sorted tuple of variable names; () is the constant.
    """

    __slots__ = ("terms",)

    def __init__(self, terms=None):
        if terms is None:
            terms = {}
        elif isinstance(terms, dict):
            pass
        elif isinstance(terms, str):
            terms = {(terms,): F(1)}
        else:
            terms = {(): F(terms)} if terms else {}
        self.terms = {m: F(c) for m, c in terms.items() if c != 0}

    def __add__(self, other):
        out = dict(self.terms)
        for m, c in Poly._coerce(other).terms.items():
            out[m] = out.get(m, F(0)) + c
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -c for m, c in self.terms.items()})

    def __sub__(self, other):
        return self + (-Poly._coerce(other))

    def __rsub__(self, other):
        return Poly._coerce(other) + (-self)

    def __mul__(self, other):
        other = Poly._coerce(other)
        out = {}
        for m1, c1 in self.terms.items():
            for m2, c2 in other.terms.items():
                m = tuple(sorted(m1 + m2))
                out[m] = out.get(m, F(0)) + c1 * c2
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        out = Poly(1)
        for _ in range(n):
            out = out * self
        return out

    @staticmethod
    def _coerce(v):
        return v if isinstance(v, Poly) else Poly(v)

    def is_zero(self):
        return not self.terms


def Pvar(name):
    return Poly(name)


def Tpoly(n):
    """Triangular number T(n) = n(n+1)/2 as a polynomial in n."""
    return n * (n + 1) * F(1, 2)


def C2poly(n):
    return n * (n - 1) * F(1, 2)


# --------------------------------------------------------------- four tests
def maxwell_ok(parts, m):
    return sum(C2(a) for a in parts) <= T(m)


def pair_fails_sum(s, m):
    """Pair test fails for a pair with size sum s at parameter m."""
    z = s - m
    return z >= 3 and s < T(z)


def pair_test_ok(parts, m):
    if len(parts) < 2:
        return True
    n = len(parts)
    for i in range(n):
        for j in range(i + 1, n):
            if pair_fails_sum(parts[i] + parts[j], m):
                return False
    return True


def triple_test_ok(parts, m):
    if len(parts) < 3 or 2 * max(parts) <= m:
        return True
    for tri in choose(parts, 3):
        s = sum(T(max(0, a + b - m)) for a, b in choose(tri, 2))
        s -= T(max(0, sum(tri) - 2 * m))
        if s > sum(tri):
            return False
    return True


def star_excess(parts, m):
    """Star test excess: sum_j max(0, T(z_1j)-a_j) - a_1 (positive means fail)."""
    total = 0
    a1 = parts[0]
    for b in parts[1:]:
        z = a1 + b - m
        if z > 0:
            v = T(z) - b
            if v > 0:
                total += v
    return total - a1


def all_four_tests(parts, m):
    return (maxwell_ok(parts, m) and pair_test_ok(parts, m)
            and triple_test_ok(parts, m) and star_excess(parts, m) <= 0)


# --------------------------------------------------------------- Gale witness
def gale_witness_rows(parts, m, salt):
    """Same-part symmetric-product rows with the largest part as coordinate
    frame; its C2(a_1) equations pivot on the off-diagonal columns (i,j) with
    j < a_1, which are deleted. Remaining columns: all m diagonals plus the
    off-diagonal pairs (i,j) with j >= a_1."""
    a1 = parts[0]
    keep = [(i, j) for i in range(m) for j in range(i + 1, m) if j >= a1]
    rows = []
    counter = 0
    for size in parts[1:]:
        vecs = []
        for _ in range(size):
            counter += 1
            vecs.append([det_int("jw%d:%d:%d" % (salt, counter, i), 0, 2)
                         for i in range(m)])
        for x, y in choose(vecs, 2):
            rows.append([x[i] * y[i] for i in range(m)]
                        + [x[i] * y[j] + x[j] * y[i] for (i, j) in keep])
    return rows


def gale_rank_mod(parts, m, salt, p=PRIME):
    return C2(parts[0]) + rank_mod(gale_witness_rows(parts, m, salt), p)


def integer_rank(rows):
    """Fraction-free Bareiss elimination. Each division is exact."""
    if not rows:
        return 0
    rank, previous = 0, 1
    width = len(rows[0])
    for col in range(width):
        pivot_index = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
        if pivot_index is None:
            continue
        rows[rank], rows[pivot_index] = rows[pivot_index], rows[rank]
        pivot = rows[rank][col]
        suffix = rows[rank][col + 1:]
        for i in range(rank + 1, len(rows)):
            row = rows[i]
            factor = row[col]
            row[col + 1:] = [(pivot * right - factor * left) // previous
                             for right, left in zip(row[col + 1:], suffix)]
            row[col] = 0
        previous = pivot
        rank += 1
        if rank == len(rows):
            break
    return rank


def gale_rank_q(parts, m, salt):
    return C2(parts[0]) + integer_rank(gale_witness_rows(parts, m, salt))


def gale_witness(parts, m, c, salts=8):
    """Find a salt whose witness has full row rank c (mod prime and over Q)."""
    for salt in range(salts):
        if gale_rank_mod(parts, m, salt) == c:
            return salt
    return -1


# --------------------------------------------------------------- primal side
def labels_of(parts):
    lab = []
    for i, n in enumerate(parts):
        lab += [i] * n
    return lab


def rigidity_rows(parts, pts):
    lab = labels_of(parts)
    N = len(lab)
    d = len(pts[0])
    rows = []
    for u in range(N):
        for v in range(u + 1, N):
            if lab[u] != lab[v]:
                r = [0] * (d * N)
                for c in range(d):
                    diff = pts[u][c] - pts[v][c]
                    r[d * u + c] = diff
                    r[d * v + c] = -diff
                rows.append(r)
    return rows


def sym_row(x, y, m):
    """Coordinate row of the symmetrized product x*y in Sym^2(Q^m)."""
    out = []
    for p in range(m):
        for q in range(p, m):
            if p == q:
                out.append(x[p] * y[p])
            else:
                out.append(x[p] * y[q] + x[q] * y[p])
    return out


def gale_dual(parts, pts):
    """Gale vectors from an explicit framework: kernel of the transpose of
    the augmented point matrix. Returns (X, m) with X[u] the Gale vector."""
    N = len(pts)
    d = len(pts[0])
    aug = [[1] + [F(c) for c in p] for p in pts]
    if rank_q(aug) != d + 1:
        return None, 0
    at = [[aug[u][c] for u in range(N)] for c in range(d + 1)]
    ns = nullspace_q(at, N)
    m = len(ns)
    X = [[ns[j][u] for j in range(m)] for u in range(N)]
    return X, m


def gale_rows_full(parts, X, m):
    lab = labels_of(parts)
    N = len(lab)
    rows = []
    for u in range(N):
        for v in range(u + 1, N):
            if lab[u] == lab[v]:
                rows.append(sym_row(X[u], X[v], m))
    return rows


def sample_points(parts, d, salt):
    N = sum(parts)
    return [[det_int("pt%d:%d:%d" % (salt, u, c), 0, 2) % 23 - 11
             for c in range(d)] for u in range(N)]


# --------------------------------------------------------------- direct subspaces
def sym2_basis_rows(B):
    """Rows spanning Sym^2(rowspan B) in coordinates (p,q), p <= q."""
    k = len(B)
    m = len(B[0])
    rows = []
    for i in range(k):
        for j in range(i, k):
            r = []
            for p in range(m):
                for q in range(p, m):
                    if p == q:
                        r.append(B[i][p] * B[j][p])
                    else:
                        r.append(B[i][p] * B[j][q] + B[i][q] * B[j][p])
            rows.append(r)
    return rows


def random_basis(k, m, salt, tag):
    """Deterministic k x m integer matrix of full row rank."""
    attempt = 0
    while True:
        B = [[det_int("%s:%d:%d:%d" % (tag, salt, attempt, i * m + j), 0, 2) % 19 - 9
              for j in range(m)] for i in range(k)]
        if rank_mod(B, PRIME) == k:
            return B
        attempt += 1


def direct_subset_dims(parts, m, salt):
    """Direct all-subsets computation of dim W_I for random generic subspaces
    with the given part dimensions in Q^m. Returns (dims, generic_ok) where
    dims maps each nonempty subset I (tuple of indices) to dim W_I.

    Subsets containing part 0 use the quotient identity
    rank(Sym^2 L_0 + rest) = T(a_0) + rank(rest mod Sym^2 L_0), by using a
    coordinate frame for L_0, so the quotient just omits its columns."""
    frame = [[int(i == j) for j in range(m)] for i in range(parts[0])]
    subs = [frame] + [random_basis(k, m, salt, "sub%d" % i)
                      for i, k in enumerate(parts[1:], 1)]
    n = len(parts)
    generic = True
    for i in range(n):
        for j in range(i + 1, n):
            if rank_mod(subs[i] + subs[j], PRIME) != min(m, parts[i] + parts[j]):
                generic = False
    for tri in choose(range(n), 3):
        stacked = subs[tri[0]] + subs[tri[1]] + subs[tri[2]]
        if rank_mod(stacked, PRIME) != min(m, sum(parts[i] for i in tri)):
            generic = False
    sym2 = [sym2_basis_rows(B) for B in subs[1:]]
    dims = {(i,): 0 for i in range(n)}
    free = [k for k, (_, q) in enumerate((p, q) for p in range(m)
                                         for q in range(p, m)) if q >= parts[0]]
    proj = [[[row[k] for k in free] for row in block] for block in sym2]
    for r in range(2, n + 1):
        for I in choose(range(n), r):
            if 0 in I:
                others = [i for i in I if i != 0]
                rows = []
                for i in others:
                    rows.extend(proj[i - 1])
                dims[I] = sum(T(parts[i]) for i in others) - rank_mod(rows, PRIME)
            else:
                rows = []
                for i in I:
                    rows.extend(sym2[i - 1])
                dims[I] = sum(T(parts[i]) for i in I) - rank_mod(rows, PRIME)
    return dims, generic


# --------------------------------------------------------------- classification
EXPECTED_TABLE = {
    2: (2, 0, 0, 0, 1, 0), 3: (9, 0, 0, 0, 1, 0), 4: (78, 3, 0, 0, 2, 0),
    5: (503, 12, 0, 1, 4, 0), 6: (2744, 36, 0, 4, 7, 0),
    7: (14386, 87, 0, 8, 12, 0), 8: (74255, 190, 1, 16, 20, 1),
    9: (384575, 379, 4, 26, 31, 3), 10: (2009875, 704, 11, 45, 44, 8),
    11: (10615530, 1246, 22, 72, 61, 21),
    12: (56627218, 2138, 45, 109, 83, 39),
    13: (304790690, 3541, 87, 157, 110, 74),
    14: (1653652276, 5678, 157, 223, 141, 131),
    15: (9035811640, 8914, 256, 321, 178, 211),
    16: (49686252284, 13734, 432, 438, 221, 331),
}

EXPECTED_DIGESTS = {
    2: "4f53cda18c2baa0c0354bb5f9a3ecbe5ed12ab4d8e11ba873c2f11161202b945",
    3: "4f53cda18c2baa0c0354bb5f9a3ecbe5ed12ab4d8e11ba873c2f11161202b945",
    4: "4f53cda18c2baa0c0354bb5f9a3ecbe5ed12ab4d8e11ba873c2f11161202b945",
    5: "4f53cda18c2baa0c0354bb5f9a3ecbe5ed12ab4d8e11ba873c2f11161202b945",
    6: "4f53cda18c2baa0c0354bb5f9a3ecbe5ed12ab4d8e11ba873c2f11161202b945",
    7: "4f53cda18c2baa0c0354bb5f9a3ecbe5ed12ab4d8e11ba873c2f11161202b945",
    8: "8322b7699fb9233314e4f06ed9a9b6b20b98a73986a3dc97caf5bf8d7485dc8c",
    9: "2382d9e187610362f1a88abcc0b3a6449d561a9314c6035a3a8ef4d7175fee4b",
    10: "17c5e02b05953c4b111f70222b1a6a7a7cd41a0566baef1b7ef2c06ac2474795",
    11: "3db2fa3076d57fb2167c4f253534cd486baa5ec2aa290804bf36721246ce8934",
    12: "7cbabd43243642bda51acf3efdaa9ba973f2c074a22c2820f903bd403a17840c",
    13: "100b644ac9491fcab3ba6baf762fe403d730936a3d1cab92738fa43b900b7152",
    14: "02dbf582eabcd481ba3164cfcc8da3d1e4a1b6ff0c5a6eaeeefa4078e758241b",
    15: "a611b98a7b6476985094baf12f285ec238380f3c870900362fd4a7638f0cd478",
    16: "5d77f930f3d127180e7831dba7abd93ef616cc56fefb1a63fb06f9cb3af2369f",
}

GF_BITS = 154


def classify(dmax):
    """Window classification for d = 2..dmax. Returns (table, exceptions)."""
    rad = 1 << GF_BITS
    ceiling = max(7, C2(dmax + 2)) - 1
    gen = [1] + [0] * ceiling
    for part in range(2, ceiling + 1):
        shift = GF_BITS * C2(part)
        for N in range(part, ceiling + 1):
            gen[N] += gen[N - part] << shift

    @cache
    def unweighted(left, cap):
        if left == 0:
            return 1
        return sum(unweighted(left - j, min(j, left - j))
                   for j in range(2, min(cap, left) + 1))

    @cache
    def ways(left, cap, budget):
        if budget < 0:
            return 0
        if left == 0:
            return 1
        if left == 1 or cap < 2 or budget < left // 2:
            return 0
        if budget >= left * (cap - 1) // 2:
            return unweighted(left, cap)
        total = 0
        for j in range(2, min(cap, left) + 1):
            total += ways(left - j, min(j, left - j),
                          min(budget - C2(j), C2(left - j)))
        return total

    def tails(left, cap, budget):
        if left == 0:
            yield (), 0
            return
        for j in range(2, min(left, cap) + 1):
            if C2(j) > budget:
                break
            for tail, c in tails(left - j, j, budget - C2(j)):
                yield (j,) + tail, c + C2(j)

    exceptions = {}

    def known(t, N, c, d):
        t = list(t)
        if t and t[-1] == 1:
            t.pop()
            d -= 1
            N -= 1
        if d == 1:
            return len(t) >= 2 or N <= 1
        if len(t) < 2:
            return N <= 1
        if N <= d + 1 or c > C2(N - d):
            return False
        if N >= max(7, C2(d + 2)):
            return True
        if pair_fails_sum(t[0] + t[1], N - d - 1):
            return False
        return tuple(t) not in exceptions[d]

    table = {}
    for d in range(2, dmax + 1):
        threshold = max(7, C2(d + 2))
        min_m = threshold - d - 1
        # At the threshold the worst Maxwell cost is attained at (m, d+1).
        # Its margin is m - C2(d+1), which grows with the order.
        check(threshold >= 3 * d + 1 and min_m >= C2(d + 1),
              "large-graph merge hypotheses d=%d" % d)
        limit = threshold - 1
        exc = exceptions[d] = set()
        count = flex = wits = small = merged = inherited_n = 0
        for N in range(d + 2, limit + 1):
            m = N - d - 1
            before = count
            possible = {e[0] for e in exc if sum(e) == N - 1}
            todo = []
            for a in range(2, m + 1):
                for b in range(2, min(a, N - a) + 1):
                    left = N - a - b
                    cost = C2(a) + C2(b)
                    budget = C2(m + 1) - cost
                    if budget < 0:
                        continue
                    num = ways(left, b, budget)
                    count += num
                    if num == 0:
                        continue
                    if pair_fails_sum(a + b, m):
                        flex += num
                        continue
                    if (a >= 3 and N >= d + 3
                            and cost - a + 1 + left * (b - 1) // 2 <= C2(m)
                            and not pair_fails_sum(a + b, m - 1)
                            and not (possible & {a - 1, a})):
                        continue
                    for tail, tc in tails(left, b, budget):
                        todo.append(((a, b) + tail, cost + tc))
            bound = (1 << (GF_BITS * (C2(m + 1) + 1))) - 1
            check(count - before == (gen[N] & bound) % (rad - 1),
                  "generating-function count d=%d N=%d" % (d, N))
            todo.sort(key=lambda tc: len(tc[0]))
            for t, c in todo:
                inherited = False
                for i, a in enumerate(t):
                    if c - a + 1 > C2(m):
                        break
                    if i and t[i - 1] == a:
                        continue
                    s = tuple(sorted(t[:i] + (a - 1,) + t[i + 1:], reverse=True))
                    if known(s, N - 1, c - a + 1, d):
                        inherited = True
                        break
                if inherited:
                    inherited_n += 1
                    continue
                if not triple_test_ok(t, m):
                    exc.add(t)
                    continue
                if star_excess(t, m) > 0:
                    exc.add(t)
                    continue
                if len(t) <= 3:
                    small += 1
                    continue
                s = tuple(sorted(t[:-2] + (t[-2] + t[-1],), reverse=True))
                if known(s, N, c + t[-2] * t[-1], d):
                    merged += 1
                    continue
                salt = gale_witness(t, m, c)
                check(salt >= 0, "gale witness d=%d %s" % (d, t))
                wits += 1
        digest = hashlib.sha256(repr(sorted(exc)).encode()).hexdigest()
        table[d] = (count, flex, len(exc), wits, small, merged, inherited_n, digest)
        print("  [W] d=%d window=%d pair=%d extra=%d gale=%d small=%d merge=%d "
              "inherited=%d digest=%s" % (d, count, flex, len(exc), wits,
                                          small, merged, inherited_n, digest))
        print("CNT %d %d %d %d %d" % (d, count, flex, len(exc), wits))
        print("EXC %d %s" % (d, digest))
        if d in EXPECTED_TABLE:
            exp = EXPECTED_TABLE[d]
            check((count, flex, len(exc), wits, small, merged) == exp,
                  "expected table d=%d got %s want %s"
                  % (d, (count, flex, len(exc), wits, small, merged), exp))
        if d in EXPECTED_DIGESTS:
            check(digest == EXPECTED_DIGESTS[d], "exception digest d=%d" % d)
    return table, exceptions


# --------------------------------------------------------------- sections
def section_prime():
    ok = all(PRIME % i for i in range(2, isqrt(PRIME) + 1))
    check(ok, "prime %d" % PRIME)
    print("  [P] witness prime %d certified by trial division" % PRIME)


def section_triple_theorem():
    x, y, t, h = (Pvar(v) for v in "xyth")
    l = x + y - t + h
    lhs = Tpoly(l) - (l - x) * (l - y) + C2poly(h)
    rhs = Tpoly(x) + Tpoly(y) - Tpoly(t) + h * t
    check((lhs - rhs).is_zero(), "triple identity residual %s" % (lhs - rhs).terms)
    print("  [T] triple identity T(l)-(l-x)(l-y)+C(h,2) = T(x)+T(y)-T(t)+h*t "
          "holds as an exact polynomial identity (l = x+y-t+h)")
    a, b, c, t = (Pvar(v) for v in "abct")
    m = a + b + c + t
    A, B, C = m - a, m - b, m - c
    ab, ac, bc = A + B - m, A + C - m, B + C - m
    check(all(form.terms == expected.terms
              for form, expected in ((ab, c + t), (ac, b + t), (bc, a + t))),
          "positive triple branch forms")
    check((C - ac - bc + t).is_zero(), "positive triple branch h = 0")
    cases = 0
    bad = 0
    for m in range(2, 21):
        for a in range(2, m + 1):
            for b in range(2, m + 1):
                for c in range(2, m + 1):
                    xx = max(0, a + c - m)
                    yy = max(0, b + c - m)
                    tt = max(0, a + b + c - 2 * m)
                    ll = max(0, c + min(m, a + b) - m)
                    hh = ll - xx - yy + tt
                    cases += 1
                    if hh * tt != 0 or hh < 0:
                        bad += 1
    check(bad == 0, "h*t case analysis: %d bad of %d" % (bad, cases))
    print("  [T] generic case analysis h*t = 0 (and h >= 0) on all %d integer "
          "tuples 2<=a,b,c<=m<=20" % cases)


def section_infinite_family():
    j = Pvar("j")
    surplus = Tpoly(9 * j) - Tpoly(9 * j - 2) - 15 * j - (3 * j - 1)
    check(surplus.is_zero(), "family surplus identity %s" % surplus.terms)
    star = (15 * j - 6 * j) - (9 * j - 1) - 1
    check(star.is_zero(), "family star identity %s" % star.terms)
    print("  [F] infinite family (9j-1, 6^j) at d=6j-2: symbolic Maxwell "
          "surplus 3j-1 and star excess exactly 1")
    for jj in range(3, 41):
        parts = (9 * jj - 1,) + (6,) * jj
        m = 9 * jj
        d = 6 * jj - 2
        check(sum(parts) - d - 1 == m, "family m j=%d" % jj)
        check(T(m) - sum(C2(a) for a in parts) == 3 * jj - 1,
              "family surplus j=%d" % jj)
        check(pair_test_ok(parts, m), "family pairs j=%d" % jj)
        check(triple_test_ok(parts, m), "family triples j=%d" % jj)
        check(star_excess(parts, m) == 1, "family star j=%d" % jj)
    print("  [F] integer re-check of all four tests for j = 3..40: pairs and "
          "triples pass, star exceeds by exactly 1")
    parts = (26, 6, 6, 6)
    m = 27
    c = sum(C2(a) for a in parts)
    salt = gale_witness(parts, m, c - 1)
    check(salt >= 0, "family witness j=3 modular")
    if salt >= 0:
        check(gale_rank_q(parts, m, salt) == c - 1, "family witness j=3 exact Q")
        print("  [F] rank witness at j=3: K_{26,6,6,6} d=16 m=27 Gale rank "
              "%d of %d (mod %d and exact over Q), deficiency exactly 1"
              % (c - 1, c, PRIME))


def section_gale_identity():
    samples = [((2, 2, 2), 3), ((3, 3), 2), ((4, 4), 3), ((3, 3, 1), 3),
               ((5, 2, 2), 3), ((4, 3, 2), 4), ((3, 3, 3), 5), ((2, 2, 2, 2), 4)]
    done = 0
    for parts, d in samples:
        N = sum(parts)
        c = sum(C2(a) for a in parts)
        ok = False
        for salt in range(6):
            pts = sample_points(parts, d, salt)
            X, m = gale_dual(parts, pts)
            if X is None or m != N - d - 1:
                continue
            rR = rank_q(rigidity_rows(parts, pts))
            rG = rank_q(gale_rows_full(parts, X, m))
            check(rR == d * N - C2(d + 1) - c + rG,
                  "gale identity %s d=%d salt=%d: %d vs %d"
                  % (parts, d, salt, rR, d * N - C2(d + 1) - c + rG))
            ok = True
            done += 1
            break
        check(ok, "gale identity sample %s d=%d non-degenerate" % (parts, d))
    print("  [G] primal<->Gale identity rank R = dN-C(d+1,2)-c+rank Gale "
          "exact over Q on %d sample frameworks (affine span checked)" % done)


def triple_violation(parts, m):
    """Max over triples of (relation dimension - part sum); positive means fail."""
    worst = 0
    for tri in choose(parts, 3):
        s = sum(T(max(0, a + b - m)) for a, b in choose(tri, 2))
        s -= T(max(0, sum(tri) - 2 * m))
        worst = max(worst, s - sum(tri))
    return worst


def check_boundary_example(parts, d, name, deficiency, direct=True):
    """One boundary example: four-test arithmetic, exact + modular Gale
    witness, primal modular rank, and direct all-subsets subspace check of
    the general dimension formula."""
    N = sum(parts)
    m = N - d - 1
    c = sum(C2(a) for a in parts)
    target = d * N - C2(d + 1)
    print("  [B] %s d=%d m=%d N=%d c=%d target=%d" % (name, d, m, N, c, target))
    check(maxwell_ok(parts, m), "%s maxwell" % name)
    check(pair_test_ok(parts, m), "%s pairs" % name)
    tv = triple_violation(parts, m)
    excess = star_excess(parts, m)
    check(deficiency == max(tv, excess, 0),
          "%s lower bound tv=%d excess=%d deficiency=%d" % (name, tv, excess, deficiency))
    salt = gale_witness(parts, m, c - deficiency)
    check(salt >= 0, "%s gale witness modular" % name)
    if salt >= 0:
        rq = gale_rank_q(parts, m, salt)
        check(rq == c - deficiency, "%s gale exact Q rank %d" % (name, rq))
        print("      triple violation %d, star excess %d; Gale witness rank "
              "%d of %d (mod %d, exact Q)" % (tv, excess, c - deficiency, c, PRIME))
    pts = None
    for psalt in range(6):
        cand = sample_points(parts, d, 100 + psalt)
        X, mm = gale_dual(parts, cand)
        if X is not None and mm == m:
            pts = cand
            break
    check(pts is not None, "%s primal framework non-degenerate" % name)
    if pts is not None:
        rR = rank_mod(rigidity_rows(parts, pts), PRIME)
        check(rR == target - deficiency,
              "%s primal rank %d vs %d" % (name, rR, target - deficiency))
        print("      primal rigidity rank %d of %d at an explicit integer "
              "framework (mod %d)" % (rR, target, PRIME))
    if direct:
        got = 0
        for dsalt in range(2):
            dims, generic = direct_subset_dims(parts, m, 200 + dsalt)
            if not generic:
                continue
            best = 0
            argmax = None
            for I, w in dims.items():
                val = w - sum(parts[i] for i in I)
                if val > best:
                    best = val
                    argmax = I
            ok = best == deficiency
            for I, w in dims.items():
                if len(I) == 2:
                    i, j = I
                    z = max(0, parts[i] + parts[j] - m)
                    if w != T(z):
                        ok = False
                if len(I) == 3:
                    s = sum(T(max(0, parts[p] + parts[q] - m))
                            for p, q in choose(I, 2))
                    s -= T(max(0, sum(parts[i] for i in I) - 2 * m))
                    if w != s:
                        ok = False
            check(ok, "%s direct subsets salt=%d best=%d" % (name, dsalt, best))
            if ok:
                got += 1
                full = tuple(range(len(parts)))
                print("      direct all-subsets W_I (salt %d): max_I(dim W_I - "
                      "sum a_i) = %d at I=%s, dim W_full = %d"
                      % (dsalt, best, argmax, dims[full]))
        check(got >= 2, "%s direct subset confirmations %d" % (name, got))


def section_boundary():
    check_boundary_example((10, 6, 4), 8, "K_{10,6,4}", 1)
    check_boundary_example((12, 6, 5), 9, "K_{12,6,5}", 2)
    check_boundary_example((17, 7, 4, 4), 13, "K_{17,7,4,4}", 1)
    check_boundary_example((17, 8, 6, 5), 16, "K_{17,8,6,5}", 1)
    check_boundary_example((26, 6, 6, 6), 16, "K_{26,6,6,6}", 1)


def partitions_ge2(n, cap):
    """All nonincreasing partitions of n with every part in [2, cap]."""
    if n == 0:
        yield ()
        return
    for first in range(min(n, cap), 1, -1):
        for rest in partitions_ge2(n - first, first):
            yield (first,) + rest


def section_direct_enumeration(exceptions, dmax):
    """Brute-force re-decision of every window tuple for d <= 8: enumerate all
    partitions directly (no grouping, no shortcuts), evaluate the four tests,
    and compare with the classification decision. Also verifies that testing
    only the largest pair sum is equivalent to testing every pair, and that
    Maxwell-tight boundary tuples exist and are decided with equality allowed."""
    top = min(dmax, 8)
    total_win = total_flex = tight = 0
    mono_bad = 0
    for d in range(2, top + 1):
        limit = max(7, C2(d + 2)) - 1
        win = flex = 0
        pair_fail_list = []
        for N in range(d + 2, limit + 1):
            m = N - d - 1
            for t in partitions_ge2(N, m):
                if not maxwell_ok(t, m):
                    continue
                win += 1
                if sum(C2(a) for a in t) == T(m):
                    tight += 1
                pairs = pair_test_ok(t, m)
                if pairs != (not pair_fails_sum(t[0] + t[1], m)):
                    mono_bad += 1
                rigid = pairs and triple_test_ok(t, m) and star_excess(t, m) <= 0
                classified_flex = (not pairs) or (t in exceptions[d])
                if rigid == classified_flex:
                    check(False, "direct enumeration mismatch d=%d %s" % (d, t))
                if not rigid:
                    flex += 1
                    if not pairs:
                        pair_fail_list.append(t)
        total_win += win
        total_flex += flex
        shown = pair_fail_list if d <= 5 else "%d tuples" % len(pair_fail_list)
        print("  [E] d=%d direct enumeration: window=%d flexible=%d pair-failures=%s"
              % (d, win, flex, shown))
        check(win == EXPECTED_TABLE[d][0], "direct window count d=%d" % d)
        check(flex == EXPECTED_TABLE[d][1] + EXPECTED_TABLE[d][2],
              "direct flex count d=%d" % d)
    check(mono_bad == 0, "pair monotonicity violations %d" % mono_bad)
    check(tight > 0, "no Maxwell-tight window tuples found")
    print("  [E] pair-sum monotonicity holds on every window tuple; "
          "%d Maxwell-tight boundary tuples decided with equality allowed" % tight)
    if top >= 8:
        check(total_win == 91977 and total_flex == 329,
              "d<=8 totals %d %d" % (total_win, total_flex))
        print("  [E] d<=8 totals: %d window tuples, %d flexible, %d rigid"
              % (total_win, total_flex, total_win - total_flex))


def section_obstructions(exceptions, dmax):
    if dmax >= 8:
        check(exceptions[8] == {(10, 6, 4)}, "d=8 unique exception %s" % exceptions[8])
        for d in range(2, 8):
            check(not exceptions[d], "d=%d no further exceptions" % d)
        print("  [X] d<=8: unique reduced exception K_{10,6,4} at d=8 "
              "(triple violation 1, star excess 1)")
        t = (10, 6, 4)
        m = sum(t) - 8 - 1
        check(triple_violation(t, m) == 1, "K_{10,6,4} triple violation")
        check(star_excess(t, m) == 1, "K_{10,6,4} star excess")
    if dmax >= 9:
        want9 = {(12, 6, 5), (13, 6, 5), (14, 7, 4), (15, 7, 4)}
        check(exceptions[9] == want9, "d=9 exceptions %s" % sorted(exceptions[9]))
        print("  [X] d=9: exactly four exceptions %s" % sorted(exceptions[9]))
    if dmax >= 13:
        check((17, 7, 4, 4) in exceptions[13], "d=13 contains (17,7,4,4)")
    if dmax >= 16:
        check((17, 8, 6, 5) in exceptions[16], "d=16 contains (17,8,6,5)")
        check((26, 6, 6, 6) in exceptions[16], "d=16 contains (26,6,6,6)")
        print("  [X] d=13 and d=16 boundary obstructions present in the "
              "exception sets")
    # singleton inheritance: K_{10,6,4,1} at d=9 reduces to K_{10,6,4} at d=8
    if dmax >= 9:
        t = (10, 6, 4, 1)
        red = list(t)
        dd = 9
        while red and red[-1] == 1:
            red.pop()
            dd -= 1
        check(tuple(red) == (10, 6, 4) and dd == 8, "singleton reduction")
        check(tuple(red) in exceptions[dd], "inherited exception membership")
        print("  [X] singleton inheritance: K_{10,6,4,1} at d=9 reduces to "
              "K_{10,6,4} at d=8 (flexible)")


def main():
    parsed = parse_cli(sys.argv[1:])
    if parsed is None:
        sys.stderr.write(USAGE + "\n")
        sys.exit(2)
    mode, dmax = parsed
    stored = None
    if mode == "check":
        try:
            stored = read_certificate()
        except (OSError, ValueError, RecursionError) as exc:
            check(False, "certificate refused: %s" % type(exc).__name__)
            print("RESULT: FAIL")
            sys.exit(1)
    print("verify_junglew_d16: exact classification check, dmax =", dmax)
    section_prime()
    section_triple_theorem()
    section_infinite_family()
    section_gale_identity()
    section_boundary()
    table, exceptions = classify(dmax)
    section_direct_enumeration(exceptions, dmax)
    section_obstructions(exceptions, dmax)
    digest = hashlib.sha256(repr(sorted(table.items())).encode()).hexdigest()
    print("classification-table sha256:", digest)
    print("checks:", NCHECK[0], "failures:", len(FAILS))
    if mode != "run" and not FAILS:
        expected = canonical_bytes(build_certificate(table, dmax))
        stamp = hashlib.sha256(expected).hexdigest()
        if mode == "write":
            path = cert_path()
            if path.is_symlink():
                check(False, "certificate destination is a symlink")
            else:
                try:
                    path.write_bytes(expected)
                except OSError:
                    check(False, "certificate write failed")
                else:
                    print("certificates: %s sha256 %s written" % (CERT_NAME, stamp))
        else:
            error = certificate_error(stored, expected)
            check(error is None, error)
            if error is None:
                print("certificates: %s sha256 %s status ok" % (CERT_NAME, stamp))
    if FAILS:
        print("RESULT: FAIL")
        sys.exit(1)
    print("RESULT: PASS")


if __name__ == "__main__":
    main()
