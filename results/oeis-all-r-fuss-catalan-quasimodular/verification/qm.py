"""Exact arithmetic in Q[E2, E4, E6], re-implementing the definitions of `Challenge.lean`.

Pure standard library (`fractions`). Nothing here is derived from the Lean proofs: the module
transcribes the *definitions* (`QPoly.theta`, `cLadder`, `hQM`, `FPS.invUnit`, `FPS.pow`,
`psiCoeff`, `betaK`, `fussCatalan`, `masterFormula`, `Sigma1`, ..., `E12`, `Delta`) so that the
theorem statements can be re-checked by an independent computation, and adds the Eisenstein
q-series evaluation map that the Lean development deliberately leaves out.
"""
from fractions import Fraction as Fr
from math import factorial

ZERO = {}
ONE = {(0, 0, 0): Fr(1)}
E2 = {(1, 0, 0): Fr(1)}
E4 = {(0, 1, 0): Fr(1)}
E6 = {(0, 0, 1): Fr(1)}

def clean(p):
    return {m: c for m, c in p.items() if c != 0}

def add(p, q):
    r = dict(p)
    for m, c in q.items():
        r[m] = r.get(m, 0) + c
    return clean(r)

def smul(c, p):
    c = Fr(c)
    return clean({m: c * v for m, v in p.items()})

def sub(p, q):
    return add(p, smul(-1, q))

def mul(p, q):
    r = {}
    for (a, b, c), v in p.items():
        for (a2, b2, c2), w in q.items():
            k = (a + a2, b + b2, c + c2)
            r[k] = r.get(k, 0) + v * w
    return clean(r)

def theta(p):
    """Ramanujan derivation, 'push' form: apply the Leibniz rule monomial by monomial."""
    r = {}
    def bump(k, v):
        r[k] = r.get(k, 0) + v
    for (a, b, c), v in p.items():
        # theta(E2)=(E2^2-E4)/12, theta(E4)=(E2E4-E6)/3, theta(E6)=(E2E6-E4^2)/2
        bump((a + 1, b, c), v * (Fr(a, 12) + Fr(b, 3) + Fr(c, 2)))
        if a >= 1: bump((a - 1, b + 1, c), -v * Fr(a, 12))
        if b >= 1: bump((a, b - 1, c + 1), -v * Fr(b, 3))
        if c >= 1: bump((a, b + 2, c - 1), -v * Fr(c, 2))
    return clean(r)

def theta_pull(p, support):
    """Literal transcription of the Lean `QPoly.theta` ('pull' form), evaluated on `support`."""
    r = {}
    g = lambda m: p.get(m, Fr(0))
    for (a, b, c) in support:
        v = Fr(0)
        if a >= 1: v += (Fr(a - 1, 12) + Fr(b, 3) + Fr(c, 2)) * g((a - 1, b, c))
        if b >= 1: v += -Fr(a + 1, 12) * g((a + 1, b - 1, c))
        if c >= 1: v += -Fr(b + 1, 3) * g((a, b + 1, c - 1))
        if b >= 2: v += -Fr(c + 1, 2) * g((a, b - 2, c + 1))
        if v != 0: r[(a, b, c)] = v
    return r

def weight(m):
    return 2 * m[0] + 4 * m[1] + 6 * m[2]

def wproj(w, p):
    return {m: c for m, c in p.items() if weight(m) == w}

def monos(w):
    return [(a, b, c) for c in range(w // 6 + 1) for b in range((w - 6 * c) // 4 + 1)
            for a in [(w - 6 * c - 4 * b) // 2] if 2 * a + 4 * b + 6 * c == w]

# ---- power series in one variable with coefficients in Q[E2,E4,E6] (lists of dicts)
def ps_mul(f, g, n):
    out = []
    for k in range(n):
        acc = {}
        for i in range(k + 1):
            if i < len(f) and k - i < len(g) and f[i] and g[k - i]:
                acc = add(acc, mul(f[i], g[k - i]))
        out.append(acc)
    return out

def ps_inv_unit(f, n):
    """Lean `FPS.invUnit`: inverse assuming constant term 1."""
    inv = [ONE]
    for k in range(1, n):
        acc = {}
        for j in range(k):
            if k - j < len(f):
                acc = add(acc, mul(f[k - j], inv[j]))
        inv.append(smul(-1, acc))
    return inv

def ps_pow(f, k, n):
    out = [ONE] + [{} for _ in range(n - 1)]
    for _ in range(k):
        out = ps_mul(f, out, n)
    return out

_cl = [ONE]
def cLadder(m):
    while len(_cl) <= m:
        c = _cl[-1]
        _cl.append(add(smul(8, theta(c)), mul(E2, c)))
    return _cl[m]

def hQM(m):
    return smul(Fr(1, 4 ** m * factorial(2 * m + 1)), cLadder(m))

_psi = {}
def psiCoeff(k, j):
    n = (k - 1) // 2 + 1 if k >= 1 else 1
    n = max(n, j + 1)
    key = (k, n)
    if key not in _psi:
        h = [hQM(m) for m in range(n)]
        _psi[key] = ps_pow(ps_inv_unit(h, n), k, n)
    return _psi[key][j]

def betaK(r, k):
    return Fr(r) * k + Fr(k + 2, 2)

def binomQ(x, n):
    v = Fr(1)
    for i in range(n):
        v *= (Fr(x) - i)
    return v / factorial(n)

def fussCatalan(r, k):
    if k == 0: return Fr(1)
    return binomQ((Fr(r) + 1) * k, k - 1) / k

def masterFormula(r, k):
    if k == 0: return ONE
    m = k - 1
    acc = {}
    b = betaK(r, k)
    for j in range(m // 2 + 1):
        deg = m - 2 * j
        acc = add(acc, smul(b ** deg / (k * factorial(deg)), psiCoeff(k, j)))
    return acc

Sigma1 = smul(Fr(1, 24), sub(ONE, E2))
Sigma3 = smul(Fr(1, 240), sub(E4, ONE))
Sigma5 = smul(Fr(1, 504), sub(ONE, E6))
tSigma1 = theta(Sigma1); t2Sigma1 = theta(tSigma1); tSigma3 = theta(Sigma3)
E12 = add(smul(Fr(441, 691), {(0, 3, 0): Fr(1)}), smul(Fr(250, 691), {(0, 0, 2): Fr(1)}))
Delta = smul(Fr(1, 1728), sub({(0, 3, 0): Fr(1)}, {(0, 0, 2): Fr(1)}))

# ---- q-series evaluation (lists of Fractions mod q^N)
def sigma(k, n):
    return sum(d ** k for d in range(1, n + 1) if n % d == 0)

def qs_mul(f, g, N):
    out = [Fr(0)] * N
    for i, a in enumerate(f[:N]):
        if a == 0: continue
        for j, b in enumerate(g[:N - i]):
            if b: out[i + j] += a * b
    return out

def eisenstein(N):
    e2 = [Fr(1)] + [Fr(-24 * sigma(1, n)) for n in range(1, N)]
    e4 = [Fr(1)] + [Fr(240 * sigma(3, n)) for n in range(1, N)]
    e6 = [Fr(1)] + [Fr(-504 * sigma(5, n)) for n in range(1, N)]
    return e2, e4, e6

def qs_pow_table(f, kmax, N):
    t = [[Fr(1)] + [Fr(0)] * (N - 1)]
    for _ in range(kmax):
        t.append(qs_mul(t[-1], f, N))
    return t

class QEval:
    def __init__(self, N, amax=14, bmax=8, cmax=5):
        self.N = N
        e2, e4, e6 = eisenstein(N)
        self.p2 = qs_pow_table(e2, amax, N)
        self.p4 = qs_pow_table(e4, bmax, N)
        self.p6 = qs_pow_table(e6, cmax, N)
        self.cache = {}
    def mono(self, m):
        if m not in self.cache:
            a, b, c = m
            self.cache[m] = qs_mul(qs_mul(self.p2[a], self.p4[b], self.N), self.p6[c], self.N)
        return self.cache[m]
    def __call__(self, p):
        out = [Fr(0)] * self.N
        for m, v in p.items():
            s = self.mono(m)
            for i in range(self.N):
                out[i] += v * s[i]
        return out


# ---- exact linear algebra over Q
def solve_exact(cols, target):
    """Solve sum_i x_i * cols[i] = target over Q by Gauss-Jordan elimination.

    Returns (solution or None, rank, determinant or None); the determinant is only reported for
    square systems."""
    n_rows, n_cols = len(target), len(cols)
    M = [[Fr(cols[j][i]) for j in range(n_cols)] + [Fr(target[i])] for i in range(n_rows)]
    det, rank, pivots = Fr(1), 0, []
    for col in range(n_cols):
        piv = next((i for i in range(rank, n_rows) if M[i][col] != 0), None)
        if piv is None:
            det = Fr(0)
            continue
        if piv != rank:
            M[piv], M[rank] = M[rank], M[piv]
            det = -det
        det *= M[rank][col]
        inv = 1 / M[rank][col]
        M[rank] = [v * inv for v in M[rank]]
        for i in range(n_rows):
            if i != rank and M[i][col] != 0:
                f = M[i][col]
                M[i] = [a - f * b for a, b in zip(M[i], M[rank])]
        pivots.append(col)
        rank += 1
    if any(all(v == 0 for v in row[:-1]) and row[-1] != 0 for row in M):
        return None, rank, (det if n_rows == n_cols else None)
    x = [Fr(0)] * n_cols
    for i, col in enumerate(pivots):
        x[col] = M[i][-1]
    return x, rank, (det if n_rows == n_cols else None)
