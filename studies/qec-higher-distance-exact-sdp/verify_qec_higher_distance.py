#!/usr/bin/env python3
"""CANDIDATE standalone exact verifier for ((n,K,d))_q nonexistence certificates.

Pure Python standard library; all arithmetic is int / fractions.Fraction.  No floats, no third-party
imports, no assert statements (self-audited through `ast` at start-up).

Certificate methods
  lp_farkas        Shor-Laflamme + MacWilliams + Knill-Laflamme + Rains shadow LP, exact Farkas multipliers.
  sdp_terwilliger  Munne-Nemec-Huber symmetry-reduced (Terwilliger algebra of H(n,4)) SDP, exact dual:
                   rational PSD matrices Y_b (checked by exact LDL^T) + rational row multipliers nu.
Every certificate's rows / blocks are rebuilt here from integer combinatorics; the certificate supplies only
multipliers.  Positive controls (explicit stabilizer codes) are re-enumerated by brute force.
"""
import ast
import gzip
import hashlib
import json
import os
import sys
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial

HERE = os.path.dirname(os.path.abspath(__file__))
CERT_DIR = os.path.join(HERE, 'certificates')
ALLOWED_IMPORTS = {'ast', 'gzip', 'hashlib', 'json', 'os', 'sys', 'fractions', 'functools', 'math'}


class Reject(Exception):
    pass


PORTFOLIO = '84711a5f68c4b8ec6580734efca88676bd677e46eea2f0346def9fefde05ccf6'
CONTROL_SHA = 'f10e88686e32ebbc823bc032039a0a2ad57a5d1e7b791186c3fc6917d5173f07'


def need(cond, msg):
    if not cond:
        raise Reject(msg)


# ----------------------------------------------------------------------------------------------- parsing
def frac(s):
    """Strict exact parse: int, or string 'p' / 'p/q' of decimal integers.  Anything else (floats!) rejected."""
    if isinstance(s, bool):
        raise Reject('bool is not a rational')
    if isinstance(s, int):
        return Fraction(s)
    need(isinstance(s, str), 'rational must be int or string, got %s' % type(s).__name__)
    parts = s.split('/')
    need(len(parts) in (1, 2), 'bad rational %r' % s)
    for p in parts:
        body = p[1:] if p[:1] == '-' else p
        need(body.isdigit() and body.isascii(), 'bad rational %r' % s)
    num = int(parts[0])
    den = int(parts[1]) if len(parts) == 2 else 1
    need(den > 0, 'nonpositive denominator in %r' % s)
    return Fraction(num, den)


def canon_json(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':'), ensure_ascii=True)


def payload_digest(cert):
    body = {k: v for k, v in cert.items() if k != 'payload_sha256'}
    return hashlib.sha256(canon_json(body).encode()).hexdigest()


def no_number(s):
    raise Reject('non-integral JSON number ' + s)


def distinct(pairs):
    result = dict(pairs)
    need(len(result) == len(pairs), 'duplicate JSON key')
    return result


def load_cert(path):
    limit = 2 ** 20
    with (gzip.open if path.endswith('.gz') else open)(path, 'rb') as fh:
        raw = fh.read(limit + 1)
    need(len(raw) <= limit, 'oversize input')
    result = json.loads(raw.decode('ascii'), parse_float=no_number, parse_constant=no_number,
                        object_pairs_hook=distinct)
    need(type(result) is dict, 'expected JSON object')
    return result


def schema(obj, keys):
    need(type(obj) is dict and set(obj) == set(keys.split()), 'wrong fields, expected ' + keys)


# ------------------------------------------------------------------------------------- linear algebra
def ldl_psd(M):
    """Exact LDL^T.  Returns (True, D) iff the symmetric rational matrix M is PSD; M = L D L^T is rebuilt and
    compared entrywise.  Zero pivots are allowed only with an identically zero remaining column."""
    n = len(M)
    need(all(len(row) == n for row in M), 'matrix not square')
    for r in range(n):
        for c in range(n):
            if M[r][c] != M[c][r]:
                return False, 'not symmetric'
    A = [row[:] for row in M]
    L = [[Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]
    D = []
    for k in range(n):
        p = A[k][k]
        if p < 0:
            return False, 'negative pivot %d' % k
        if p == 0:
            if any(A[i][k] != 0 for i in range(k + 1, n)):
                return False, 'zero pivot with nonzero column %d' % k
            D.append(p)
            continue
        D.append(p)
        for i in range(k + 1, n):
            f = A[i][k] / p
            L[i][k] = f
            if f:
                for j in range(k + 1, n):
                    A[i][j] -= f * A[k][j]
    for i in range(n):
        for j in range(i + 1):
            s = sum(L[i][m] * D[m] * L[j][m] for m in range(j + 1))
            if s != M[i][j]:
                return False, 'LDL reconstruction mismatch'
    return True, D


# ------------------------------------------------------------------------------ coding-theory kernels
def kraw(j, i, n, Q):
    """Krawtchouk K_j(i; n, Q) = sum_s (-1)^s (Q-1)^(j-s) C(i,s) C(n-i,j-s)."""
    return sum((-1) ** s * (Q - 1) ** (j - s) * comb(i, s) * comb(n - i, j - s) for s in range(j + 1))


def shadow_coef(j, i, n, q):
    """[y^j x^(n-j)] ((q-1)x + (q+1)y)^(n-i) (y-x)^i  (general-q two-copy (anti)symmetriser shadow)."""
    return sum(comb(i, s) * (-1) ** (i - s) * comb(n - i, j - s) * (q + 1) ** (j - s) * (q - 1) ** (n - i - j + s)
               for s in range(max(0, i + j - n), min(i, j) + 1))


def poly_mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def shadow_coef_poly(j, i, n, q):
    """Independent recomputation by explicit polynomial expansion in y (x = 1 homogenised)."""
    p = [1]
    for _ in range(n - i):
        p = poly_mul(p, [q - 1, q + 1])
    for _ in range(i):
        p = poly_mul(p, [-1, 1])
    return p[j]


def lp_rows(n, K, d, q):
    """name -> (kind, [c_0..c_n]); kind 'eq': sum c_i A_i = 0, 'ge': >= 0; normalised A_0 = 1, A_i >= 0.
    KL_j  : q^n (B_j - A_j) = 0          (j < d, Knill-Laflamme)
    BA_j  : q^n (B_j - A_j) >= 0         (j >= d)          [PS_j: = 0 when K = 1, pure state A = B]
    PU_j  : A_j = 0                      (K = 1 only, 1 <= j < d: ((n,1,d)) is pure by definition)
    SH_j  : shadow S_j >= 0              (Rains; general q via two-copy (anti)symmetrisers)
    with B_j = (K / q^n) sum_i K_j(i; n, q^2) A_i  (quantum MacWilliams)."""
    N = q ** n
    rows = {}
    for j in range(n + 1):
        c = [K * kraw(j, i, n, q * q) - (N if i == j else 0) for i in range(n + 1)]
        if j < d:
            rows['KL%d' % j] = ('eq', c)
        elif K == 1:
            rows['PS%d' % j] = ('eq', c)
        else:
            rows['BA%d' % j] = ('ge', c)
    if K == 1:
        for j in range(1, d):
            rows['PU%d' % j] = ('eq', [1 if i == j else 0 for i in range(n + 1)])
    for j in range(n + 1):
        rows['SH%d' % j] = ('ge', [shadow_coef(j, i, n, q) for i in range(n + 1)])
    for name, (kind, c) in rows.items():
        need(all(type(x) is int for x in c), 'non-integer coefficient in row %s' % name)
    return rows


def lp_point_feasible(n, K, d, q, A):
    if len(A) != n + 1 or A[0] != 1 or any(a < 0 for a in A):
        return False, 'normalisation / sign'
    for name, (kind, c) in sorted(lp_rows(n, K, d, q).items()):
        v = sum(ci * ai for ci, ai in zip(c, A))
        if (kind == 'eq' and v != 0) or (kind == 'ge' and v < 0):
            return False, 'row %s violated (%s)' % (name, v)
    return True, 'ok'


# --------------------------------------------------------------------- Terwilliger algebra of H(n, 4)
def Cg(a, b):
    return comb(a, b) if 0 <= b <= a else 0


@lru_cache(maxsize=None)
def iset(n):
    return tuple((i, j, t, p) for i in range(n + 1) for j in range(n + 1) for t in range(min(i, j) + 1)
                 for p in range(t + 1) if i + j <= t + n)


def gamma(n, i, j, t, p, q=4):
    return (q - 1) ** (i + j - t) * (q - 2) ** (t - p) * factorial(n) // (
        factorial(p) * factorial(t - p) * factorial(i - t) * factorial(j - t) * factorial(n - i - j + t))


def beta(m, t, i, j, k):
    return sum((1 if (t - u) % 2 == 0 else -1) * Cg(u, t) * Cg(m - 2 * k, m - k - u) * Cg(m - k - u, i - u)
               * Cg(m - k - u, j - u) for u in range(m + 1))


def alpha(n, i, j, t, p, a, k, q=4):
    s = sum((1 if (a - g) % 2 == 0 else -1) * Cg(a, g) * Cg(t - a, p - g) * (q - 2) ** (t - a - p + g)
            for g in range(p + 1) if t - a - p + g >= 0)
    return Fraction(beta(n - a, t - a, i - a, j - a, k - a) * s, (q - 1) ** t)


@lru_cache(maxsize=None)
def tblocks(n):
    return tuple((a, k) for k in range(n + 1) for a in range(k + 1) if k <= n + a - k)


@lru_cache(maxsize=None)
def block_coeffs(n):
    """(a,k) -> (size, {(r,c): ((i,j,t,p), alpha), ...})  (Gijswijt-Schrijver-Tanaka block diagonalisation)."""
    out = {}
    for (a, k) in tblocks(n):
        sz = n + a - 2 * k + 1
        ent = {}
        for i in range(k, n + a - k + 1):
            for j in range(k, n + a - k + 1):
                lst = []
                for t in range(a, min(i, j) + 1):
                    if i + j > t + n:
                        continue
                    for p in range(t + 1):
                        cf = alpha(n, i, j, t, p, a, k)
                        if cf:
                            lst.append(((i, j, t, p), cf))
                ent[(i - k, j - k)] = tuple(lst)
        out[(a, k)] = (sz, ent)
    return out


def canon(v):
    i, j, t, p = v
    kk = i + j - t - p
    a, b, c = sorted((i, j, kk))
    return (a, b, c, t - p)


KEY0 = (0, 0, 0, 0)


def terms(n, v, which, K):
    i, j, t, p = v
    kk = i + j - t - p
    diag = (i == j == t == p)
    G = [] if (t - p) % 2 else [(canon(v), Fraction(1))]
    Bk = [(canon((kk, 0, 0, 0)), Fraction(1))]
    D = [(canon((i, 0, 0, 0)), Fraction(1))] if diag else []
    N = Fraction(2 ** n, K)
    if which == 'G1':
        return G
    if which == 'G2':
        return Bk + [(x, -c) for x, c in G]
    if which == 'G3':
        return [(x, N * c) for x, c in D] + [(x, -c) for x, c in G]
    if which == 'G4':
        return ([(KEY0, N)] if diag else []) + [(x, -N * c) for x, c in D] + [(x, -c) for x, c in Bk] + G
    raise Reject('unknown block family %r' % which)


@lru_cache(maxsize=None)
def block_entry_map(n, K, which, a, k):
    sz, ent = block_coeffs(n)[(a, k)]
    E = {}
    for r in range(sz):
        for c in range(sz):
            acc = {}
            for v, cf in ent[(r, c)]:
                for key, w in terms(n, v, which, K):
                    acc[key] = acc.get(key, Fraction(0)) + cf * w
            E[(r, c)] = {x: y for x, y in acc.items() if y != 0}
    return sz, E


@lru_cache(maxsize=None)
def sdp_rows(n, K, d):
    Akey = [canon((i, 0, 0, 0)) for i in range(n + 1)]
    Am = [3 ** i * comb(n, i) for i in range(n + 1)]
    rows = {}
    for name, (kind, c) in lp_rows(n, K, d, 2).items():
        r = {}
        for i in range(n + 1):
            if c[i]:
                r[Akey[i]] = r.get(Akey[i], Fraction(0)) + Fraction(c[i]) * Am[i]
        rows[name] = (kind, {x: y for x, y in r.items() if y != 0})
    for i in range(1, n + 1):
        rows['A%d' % i] = ('ge', {Akey[i]: Fraction(Am[i])})
    N = Fraction(2 ** n, K)
    for kk in range(n + 1):
        r = {}
        for v in iset(n):
            if (v[2] - v[3]) % 2 or v[0] + v[1] - v[2] - v[3] != kk:
                continue
            r[canon(v)] = r.get(canon(v), Fraction(0)) + gamma(n, *v)
        r[Akey[kk]] = r.get(Akey[kk], Fraction(0)) - N * Am[kk]
        rows['RS%d' % kk] = ('eq', {x: y for x, y in r.items() if y != 0})
    return rows


# --------------------------------------------------------------------------------- certificate checks
def common_header(cert):
    for f in ('id', 'q', 'n', 'K', 'd', 'method', 'claim', 'novelty', 'payload_sha256'):
        need(f in cert, 'missing field %s' % f)
    q, n, K, d = cert['q'], cert['n'], cert['K'], cert['d']
    for x in (q, n, K, d):
        need(isinstance(x, int) and not isinstance(x, bool), 'non-integer parameter')
    need(q in (2, 3), 'q must be 2 or 3')
    need(1 <= d <= n and K >= 1 and n <= 16, 'parameter range')
    need(cert['novelty'] == 'N0', 'unexpected novelty tag for this release')
    need(payload_digest(cert) == cert['payload_sha256'], 'payload digest mismatch')
    need(cert['claim'] == 'no ((%d,%d,%d))_%d quantum code exists' % (n, K, d, q), 'claim text mismatch')
    return q, n, K, d


def check_lp_farkas(cert):
    q, n, K, d = common_header(cert)
    need(cert['method'] == 'lp_farkas', 'method mismatch')
    rows = lp_rows(n, K, d, q)
    schema(cert['lp'], 'multipliers combination')
    need(type(cert['lp']['combination']) is list, 'combination array')
    mult = cert['lp']['multipliers']
    need(isinstance(mult, dict) and mult, 'empty multipliers')
    tot = [Fraction(0)] * (n + 1)
    for name in sorted(mult):
        need(name in rows, 'unknown row %s' % name)
        kind, c = rows[name]
        y = frac(mult[name])
        need(y != 0, 'explicit zero multiplier %s' % name)
        need(kind == 'eq' or y > 0, 'negative multiplier on inequality %s' % name)
        for i in range(n + 1):
            tot[i] += y * c[i]
    stated = [frac(x) for x in cert['lp']['combination']]
    need(stated == tot, 'stated combination differs from recomputed combination')
    need(all(t <= 0 for t in tot[1:]), 'combination has positive coefficient on some A_i (i>=1)')
    need(tot[0] < 0, 'constant term not negative')
    return 'LP Farkas: 0 <= sum y_r row_r = %s + sum_{i>=1} c_i A_i <= %s < 0' % (tot[0], tot[0])


def check_sdp(cert):
    q, n, K, d = common_header(cert)
    need(cert['method'] == 'sdp_terwilliger' and q == 2, 'method mismatch')
    sd = cert['sdp']
    schema(sd, 'blocks blocks_used c nu')
    need(sd['blocks_used'] == ['G1'] and type(sd['blocks']) is list and
         type(sd['nu']) is dict, 'expected G1 blocks and row multipliers')
    blocks = tblocks(n)
    acc = {}
    seen = set()
    min_piv = None
    for b in sd['blocks']:
        schema(b, 'which a k Y')
        which, a, k = b['which'], b['a'], b['k']
        need(which == 'G1' and type(a) is int and type(k) is int, 'bad family or index type')
        need((a, k) in blocks, 'bad block label')
        need((which, a, k) not in seen, 'duplicate block')
        seen.add((which, a, k))
        sz, E = block_entry_map(n, K, which, a, k)
        need(type(b['Y']) is list and len(b['Y']) == sz and
             all(type(row) is list and len(row) == sz for row in b['Y']), 'Y must be square array')
        Y = [[frac(x) for x in row] for row in b['Y']]
        need(len(Y) == sz, 'block size mismatch')
        ok, D = ldl_psd(Y)
        if not ok:
            raise Reject('Y block %s not PSD: %s' % ((which, a, k), D))
        pos = [x for x in D if x > 0]
        if pos:
            m = min(pos)
            min_piv = m if min_piv is None or m < min_piv else min_piv
        for r in range(sz):
            for c in range(sz):
                y = Y[r][c]
                if y:
                    for key, val in E[(r, c)].items():
                        acc[key] = acc.get(key, Fraction(0)) + y * val
    need(len(seen) == len(blocks), 'incomplete G1 coverage')
    rows = sdp_rows(n, K, d)
    for name in sorted(sd['nu']):
        need(name in rows, 'unknown row %s' % name)
        kind, dct = rows[name]
        v = frac(sd['nu'][name])
        need(v != 0, 'explicit zero multiplier')
        need(kind == 'eq' or v > 0, 'negative multiplier on inequality %s' % name)
        for key, val in dct.items():
            acc[key] = acc.get(key, Fraction(0)) + v * val
    bad = [key for key, val in acc.items() if key != KEY0 and val != 0]
    need(not bad, 'dual identity fails on %d Terwilliger coordinates' % len(bad))
    c0 = acc.get(KEY0, Fraction(0))
    need(c0 == frac(sd['c']), 'stated objective differs from recomputed')
    need(c0 < 0, 'dual objective not negative')
    return 'SDP dual: sum<Y_b,M_b(x)> + sum nu_r row_r(x) == (%s) x_0, x_0 = 1, %d PSD blocks, min LDL pivot %s' % (
        short(c0), len(seen), short(min_piv))


def short(x):
    if x is None:
        return 'none'
    s = str(x)
    if len(s) <= 40:
        return s
    num, den = x.numerator, x.denominator
    return '~ %d-digit / %d-digit rational, sign %s' % (len(str(abs(num))), len(str(den)), '+' if num > 0 else '-')


def check_witness(cert):
    """All SDP certificates in this release claim separation."""
    if 'lp_witness' not in cert:
        return None
    q, n, K, d = cert['q'], cert['n'], cert['K'], cert['d']
    need(type(cert['lp_witness']) is list, 'witness array')
    A = [frac(x) for x in cert['lp_witness']]
    ok, why = lp_point_feasible(n, K, d, q, A)
    need(ok, 'LP witness infeasible: ' + why)
    return 'LP-feasible witness A = (%s)' % ', '.join(str(a) for a in A)


def verify_cert(cert):
    if cert.get('method') == 'lp_farkas':
        msg = check_lp_farkas(cert)
    elif cert.get('method') == 'sdp_terwilliger':
        msg = check_sdp(cert)
        block_symmetry(cert['n'], cert['K'])
    else:
        raise Reject('unknown method')
    w = check_witness(cert)
    sdp = cert['method'] == 'sdp_terwilliger'
    if sdp:
        need(w is not None, 'SDP-over-LP claim without LP-feasible witness')
    schema(cert, 'id regime method q n K d claim implies best_known_lower published_upper '
                 'novelty novelty_note payload_sha256 ' + ('sdp lp_witness' if sdp else 'lp'))
    q, n, d, K = (cert[key] for key in ('q', 'n', 'd', 'K'))
    reg = 'C' if q == 3 else ('A' if d == 3 else 'B')
    cid = f'{reg}_q{q}_n{n}_K{K}_d{d}_' + ('sdp' if sdp else 'lp')
    need(cert['id'] == cid and cert['regime'] == reg, 'ID or regime mismatch')
    if K == 1:
        cor = (f'no pure {n}-qudit state with all {d-1}-body marginals maximally mixed '
               '(((n,1,d)) codes are pure by definition); says nothing about K >= 2')
    else:
        cor = (f'K_max(n={n},d={d})_{q} <= {K-1} (every K-dim subspace of a distance-d code '
               f'satisfies Knill-Laflamme, so a code of dim > {K} contains a (({n},{K},{d})) subcode)')
    need(cert['implies'] == cor, 'bad corollary')
    return msg, w


# ------------------------------------------------------------------------------- positive controls
def symp(u, v, n, q):
    return sum(u[i] * v[n + i] - u[n + i] * v[i] for i in range(n)) % q


def all_vectors(n, q):
    tot = q ** (2 * n)
    for idx in range(tot):
        v = []
        x = idx
        for _ in range(2 * n):
            v.append(x % q)
            x //= q
        yield tuple(v)


def rank_mod(vs, n, q):
    M = [list(v) for v in vs]
    r = 0
    for c in range(2 * n):
        p = next((i for i in range(r, len(M)) if M[i][c] % q), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        inv = pow(M[r][c], -1, q)
        M[r] = [x * inv % q for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] % q:
                f = M[i][c]
                M[i] = [(x - f * y) % q for x, y in zip(M[i], M[r])]
        r += 1
    return r


def stabilizer_enumerators(ctrl):
    q, n, k = ctrl['q'], ctrl['n'], ctrl['k']
    need(type(ctrl['gens']) is list and all(type(g) is str and
         all(ch in '012'[:q] for ch in g) for g in ctrl['gens']), 'control alphabet')
    gens = [tuple(int(ch) for ch in g) for g in ctrl['gens']]
    need(len(gens) == n - k and all(len(g) == 2 * n for g in gens), 'control shape')
    need(all(symp(g, h, n, q) == 0 for g in gens for h in gens), 'generators do not commute')
    need(rank_mod(gens, n, q) == n - k, 'generators dependent')
    A = [0] * (n + 1)
    B = [0] * (n + 1)
    for v in all_vectors(n, q):
        w = sum(1 for i in range(n) if v[i] or v[n + i])
        if all(symp(v, g, n, q) == 0 for g in gens):
            B[w] += 1
            if rank_mod(gens + [v], n, q) == n - k:
                A[w] += 1
    return A, B


def check_control(ctrl):
    q, n, k, d = ctrl['q'], ctrl['n'], ctrl['k'], ctrl['d']
    need(all(type(v) is int for v in (q, n, k, d)) and q in (2, 3) and
         1 <= d <= n and 0 <= k <= n and n <= 8 and q ** (2*n) <= 65536, 'control range')
    K = q ** k
    A, B = stabilizer_enumerators(ctrl)
    need(A[0] == 1 and B[0] == 1 and sum(A) == q ** (n - k) and sum(B) == q ** (n + k), 'group orders')
    for j in range(n + 1):    # independent check of the quantum MacWilliams normalisation
        need(q ** n * B[j] == K * sum(kraw(j, i, n, q * q) * A[i] for i in range(n + 1)), 'MacWilliams fails')
    dist = min([j for j in range(1, n + 1) if B[j] != A[j]] + [n + 1]) if k > 0 else \
        min([j for j in range(1, n + 1) if A[j]] + [n + 1])
    need(dist >= d, 'control distance %d < %d' % (dist, d))
    ok, why = lp_point_feasible(n, K, d, q, [Fraction(a) for a in A])
    need(ok, 'positive control violates LP: ' + why)
    return K, A, B, dist


# ------------------------------------------------------------------------------- algebraic identities
def identity_checks():
    out = []
    for q in (2, 3):
        Q = q * q
        for n in range(1, 9):
            for i in range(n + 1):
                for l in range(n + 1):
                    s = sum(kraw(j, i, n, Q) * kraw(l, j, n, Q) for j in range(n + 1))
                    need(s == (Q ** n if i == l else 0), 'Krawtchouk involution fails q=%d n=%d' % (q, n))
    out.append('Krawtchouk involution sum_j K_l(j)K_j(i) = Q^n delta_il  (q=2,3; n<=8)')
    for q in (2, 3):
        for n in range(1, 13):
            for i in range(n + 1):
                for j in range(n + 1):
                    need(shadow_coef(j, i, n, q) == shadow_coef_poly(j, i, n, q), 'shadow coefficient mismatch')
    out.append('shadow coefficients = explicit polynomial expansion  (q=2,3; n<=12)')
    for n in range(1, 11):
        for i in range(n + 1):
            for j in range(n + 1):
                s = sum(gamma(n, *v) for v in iset(n) if v[0] == i and v[1] == j)
                need(s == 3 ** i * comb(n, i) * 3 ** j * comb(n, j), 'gamma count fails')
        need(sum((n + a - 2 * k + 1) ** 2 for (a, k) in tblocks(n)) == len(iset(n)), 'Terwilliger dimension')
    out.append('Terwilliger: sum_v gamma = |W_i||W_j|, sum_blocks size^2 = dim A_{4,n}  (n<=10)')
    Fr = Fraction
    psd = [[[Fr(2), Fr(1)], [Fr(1), Fr(2)]], [[Fr(0), Fr(0)], [Fr(0), Fr(1)]], [[Fr(1), Fr(1)], [Fr(1), Fr(1)]],
           [[Fr(4), Fr(2), Fr(0)], [Fr(2), Fr(1), Fr(0)], [Fr(0), Fr(0), Fr(1, 10 ** 40)]]]
    notpsd = [[[Fr(1), Fr(2)], [Fr(2), Fr(1)]], [[Fr(0), Fr(1)], [Fr(1), Fr(0)]], [[Fr(1), Fr(0)], [Fr(0), Fr(-1, 10 ** 40)]],
              [[Fr(1), Fr(1)], [Fr(0), Fr(1)]], [[Fr(4), Fr(2), Fr(0)], [Fr(2), Fr(1), Fr(1, 10 ** 30)], [Fr(0), Fr(1, 10 ** 30), Fr(0)]]]
    need(all(ldl_psd(M)[0] for M in psd), 'LDL rejects a PSD matrix')
    need(not any(ldl_psd(M)[0] for M in notpsd), 'LDL accepts a non-PSD / non-symmetric matrix')
    out.append('exact LDL^T unit tests: 4 PSD (incl. singular) accepted, 5 indefinite / asymmetric rejected')
    return out


def block_symmetry(n, K):
    """Every block coefficient map is symmetric: E_b[(r,c)] == E_b[(c,r)] as linear forms (so <Y, M_b(x)> with
    symmetric Y is the Frobenius pairing with a genuinely symmetric matrix M_b(x))."""
    for (a, k) in tblocks(n):
        for which in ('G1', 'G2', 'G3', 'G4'):
            sz, E = block_entry_map(n, K, which, a, k)
            for r in range(sz):
                for c in range(r + 1, sz):
                    need(E[(r, c)] == E[(c, r)], 'block %s not symmetric' % ((which, a, k),))
    return True


# ------------------------------------------------------------------------------------------- self audit
def self_audit():
    with open(os.path.abspath(__file__), encoding='ascii') as fh:
        src = fh.read()
    tree = ast.parse(src)
    for node in ast.walk(tree):
        need(not isinstance(node, ast.Assert), 'assert statement present')
        if isinstance(node, ast.Constant):
            need(not isinstance(node.value, (float, complex)), 'float literal present')
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            need(node.func.id not in ('float', 'complex', 'eval', 'exec'), 'forbidden call %s' % node.func.id)
        if isinstance(node, ast.Import):
            need(all(a.name.split('.')[0] in ALLOWED_IMPORTS for a in node.names), 'non-stdlib import')
        if isinstance(node, ast.ImportFrom):
            need(node.module.split('.')[0] in ALLOWED_IMPORTS, 'non-stdlib import')
    return 'self-audit: 0 assert, 0 float literals, 0 float() calls, stdlib-only imports'


def cert_files():
    return sorted(f for f in os.listdir(CERT_DIR) if f.endswith('.json') or f.endswith('.json.gz'))


def check_files():
    # Check the local package for drift. Authenticity requires an external pin.
    with open(os.path.join(HERE, 'SHA256SUMS'), encoding='ascii') as fh:
        lines = fh.read().splitlines()
    expected = {os.path.relpath(os.path.join(base, f), HERE)
                for base, _, files in os.walk(HERE) for f in files
                if os.path.join(base, f) != os.path.join(HERE, 'SHA256SUMS')
                and '__pycache__' not in base.split(os.sep)}
    need(len(lines) == len(expected) == 61, 'manifest inventory')
    for line in lines:
        h, f = line.split('  ', 1)
        path = os.path.join(HERE, f)
        need(f in expected and not os.path.islink(path), 'unknown or duplicate file')
        expected.remove(f)
        with open(path, 'rb') as fh:
            actual = hashlib.sha256(fh.read()).hexdigest()
        need(actual == h and (f != 'certificates/positive_controls.json' or h == CONTROL_SHA),
             'file digest mismatch ' + f)


def main():
    fails = 0
    print('CANDIDATE exact verifier: ((n,K,d))_q nonexistence certificates')
    print(self_audit())
    for line in identity_checks():
        print('identity OK:', line)
    controls = load_cert(os.path.join(CERT_DIR, 'positive_controls.json'))['controls']
    need(type(controls) is list and len(controls) == 10, 'wrong control count')
    ctrl_K = {}
    for ctrl in controls:
        try:
            K, A, B, dist = check_control(ctrl)
            ctrl_K.setdefault((ctrl['q'], ctrl['n'], ctrl['d']), []).append(K)
            print('control OK  [[%d,%d,%d]]_%d  K=%d  A=%s  B=%s  (LP-feasible, MacWilliams exact)' % (
                ctrl['n'], ctrl['k'], dist, ctrl['q'], K, A, B))
        except Reject as e:
            fails += 1
            print('control FAIL', ctrl.get('name'), e)
    digests = []
    rows = []
    for f in cert_files():
        if f == 'positive_controls.json':
            continue
        try:
            cert = load_cert(os.path.join(CERT_DIR, f))
            msg, w = verify_cert(cert)
            need(f == cert['id'] + ('.json.gz' if 'sdp' in cert else '.json'), 'file name mismatch')
            q, n, K, d = cert['q'], cert['n'], cert['K'], cert['d']
            for (cq, cn, cd), Ks in ctrl_K.items():   # a refuted code must never be a known code
                if cq == q and cn == n and cd >= d:
                    need((1 not in Ks if K == 1 else max(Ks) < K),
                         'certificate contradicts explicit positive control')
            digests.append(cert['payload_sha256'])
            rows.append((cert['id'], cert['novelty'], f))
            print('CERT OK  %-34s %-4s %s' % (cert['id'], cert['novelty'], cert['claim']))
            print('         ' + msg)
            if w:
                print('         ' + w)
        except (Reject, KeyError, TypeError, ValueError) as e:
            fails += 1
            print('CERT FAIL %s: %s' % (f, e))
    portfolio = hashlib.sha256(''.join(sorted(digests)).encode()).hexdigest()
    print('certificates verified: %d ; failures: %d' % (len(digests), fails))
    print('novelty counts: ' + ', '.join('%s=%d' % (t, sum(1 for r in rows if r[1] == t)) for t in ('N0', 'N1', 'N2')))
    print('portfolio digest: ' + portfolio)
    if fails:
        return 1
    need(len(digests) == len(set(digests)) == 23 and portfolio == PORTFOLIO, 'release mismatch')
    check_files()
    return 0


if __name__ == '__main__':
    try:
        sys.exit(main())
    except (Reject, ValueError, TypeError, AttributeError, KeyError, OSError, EOFError, RecursionError) as exc:
        sys.exit('REJECT ' + str(exc))
