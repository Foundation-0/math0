"""Independent exact-rational recheck of the 14 certificates.

Zero shared code with the candidate: no imports from the snapshot, own derivations.
Pure stdlib, Fraction/int arithmetic only, no float literals, no bare asserts,
no true division operator (every quotient is built with Fraction(num, den)).

Usage: python3 -I -B independent_quantum_codes_recheck.py [CERT_DIR]
"""
import hashlib
import json
import math
import sys
from fractions import Fraction as Q
from pathlib import Path

DEFAULT_DIR = str(Path(__file__).resolve().parent.joinpath("certificates"))

# Independently transcribed claims: name -> (kind, n, K0, d, q).
CLAIMS = [
    ("detect09", "detect", 9, 109, 2, 2),
    ("detect11", "detect", 11, 450, 2, 2),
    ("detect13", "detect", 13, 1836, 2, 2),
    ("detect15", "detect", 15, 7454, 2, 2),
    ("detect17", "detect", 17, 30160, 2, 2),
    ("detect19", "detect", 19, 121738, 2, 2),
    ("detect21", "detect", 21, 490512, 2, 2),
    ("detect23", "detect", 23, 1973834, 2, 2),
    ("detect25", "detect", 25, 7934975, 2, 2),
    ("code05", "lp", 5, 7, 2, 2),
    ("code10", "lp", 10, 25, 3, 2),
    ("ame04", "ame", 4, 1, 3, 2),
    ("ame08", "ame", 8, 1, 5, 3),
    ("ame12", "ame", 12, 1, 7, 4),
]


class Reject(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise Reject(msg)


# ---------------------------------------------------------------- JSON intake
def _no_dupes(pairs):
    out = {}
    for k, v in pairs:
        require(k not in out, "duplicate key " + repr(k))
        out[k] = v
    return out


def _no_float(tok):
    raise Reject("non-integer JSON token " + tok[:20])


def load(path):
    with open(path, "rb") as fh:
        raw = fh.read(1 << 20)
    require(len(raw) < (1 << 20), "file too large")
    try:
        doc = json.loads(raw.decode("utf-8"), object_pairs_hook=_no_dupes,
                         parse_float=_no_float, parse_constant=_no_float)
    except (ValueError, RecursionError) as exc:
        if isinstance(exc, Reject):
            raise
        raise Reject("malformed JSON: " + type(exc).__name__)
    return raw, doc


def frac(pair):
    require(type(pair) is list and len(pair) == 2, "rational must be a 2-list")
    a, b = pair
    require(type(a) is int and type(b) is int, "rational entries must be int")
    require(b >= 1 and math.gcd(a, b) == 1, "rational not canonical")
    return Q(a, b)


# ------------------------------------------------------------ combinatorics
def poly_mul(p, r):
    out = [0] * (len(p) + len(r) - 1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(r):
                out[i + j] += x * y
    return out


def poly_pow(p, e):
    out = [1]
    for _ in range(e):
        out = poly_mul(out, p)
    return out


def macwilliams(n, qq):
    """M[j][i] = [z^j] (1+(qq-1)z)^(n-i) (1-z)^i, built by polynomial products."""
    cols = []
    for i in range(n + 1):
        col = poly_mul(poly_pow([1, qq - 1], n - i), poly_pow([1, -1], i))
        col += [0] * (n + 1 - len(col))
        cols.append(col)
    return [[cols[i][j] for i in range(n + 1)] for j in range(n + 1)]


def brute_shadow_rows(n):
    """Direct Pauli character sums: row[j][i] = sum_{|E|=j} (-1)^{|F|} chi(E,F)
    for one fixed F of weight i (Pauli Z on first i sites). Symplectic form."""
    rows = [[0] * (n + 1) for _ in range(n + 1)]
    for i in range(n + 1):
        # F = Z on sites < i: x-part 0, z-part mask
        fz = (1 << i) - 1
        for ex in range(1 << n):
            for ez in range(1 << n):
                w = bin(ex | ez).count("1")
                # E,F anticommute iff <E,F>_symp = ex.fz + ez.fx = popcount(ex & fz) odd
                chi = -1 if bin(ex & fz).count("1") % 2 else 1
                rows[w][i] += chi * (-1) ** i
    return rows


def self_tests():
    # MacWilliams involution M^2 = q^(2n) I at all portfolio lengths.
    for n, q in sorted({(c[2], c[5]) for c in CLAIMS}):
        m = macwilliams(n, q * q)
        for a in range(n + 1):
            for b in range(n + 1):
                s = sum(m[a][k] * m[k][b] for k in range(n + 1))
                require(s == (q ** (2 * n) if a == b else 0), "MacWilliams involution")
    # Shadow rows vs brute-force character sums (n <= 5).
    for n in range(1, 6):
        m = macwilliams(n, 4)
        br = brute_shadow_rows(n)
        for j in range(n + 1):
            require(br[j] == [(-1) ** i * m[j][i] for i in range(n + 1)], "shadow rows")
    # AME two-copy value vs brute subset sum (n <= 8).
    for n in range(1, 9):
        for q in (2, 3, 4):
            direct = sum(Q((-1) ** bin(s).count("1"),
                           q ** min(bin(s).count("1"), n - bin(s).count("1")))
                         for s in range(1 << n))
            require(direct == ame_value(n, q), "AME subset sum")
    # LDL^T must reject indefinite / coupled-null matrices and accept PSD ones.
    require(is_psd([[Q(0), Q(0)], [Q(0), Q(1)]]), "psd accept")
    require(is_psd([[Q(4), Q(2)], [Q(2), Q(1)]]), "psd accept singular")
    for bad in ([[0, 1], [1, 0]], [[1, 2], [2, 1]], [[-1, 0], [0, 1]], [[1, 0], [0, -1]]):
        require(not is_psd([[Q(x) for x in r] for r in bad]), "psd reject")
    # Locality constants: maximise the piecewise-affine bounds exactly.
    for n in (9, 25):
        require(locality_constants(n)[0] == 8 - Q(23, 2 * n), "C3")
        require(locality_constants(n)[1] == 6 * (1 - Q(2, n)), "C4")


def ame_value(n, q):
    return sum(Q((-1) ** w * math.comb(n, w), q ** min(w, n - w)) for w in range(n + 1))


# -------------------------------------------------------------- linear algebra
def is_psd(mat):
    """Exact LDL^T with semidefinite faces; returns bool."""
    n = len(mat)
    if n == 0 or any(len(r) != n for r in mat):
        return False
    a = [[Q(x) for x in r] for r in mat]
    for i in range(n):
        for j in range(n):
            if a[i][j] != a[j][i]:
                return False
    for k in range(n):
        d = a[k][k]
        if d < 0:
            return False
        if d == 0:
            if any(a[k][j] != 0 for j in range(k + 1, n)):
                return False
            continue
        for i in range(k + 1, n):
            f = a[i][k] * Q(d.denominator, d.numerator)
            for j in range(k + 1, n):
                a[i][j] -= f * a[k][j]
    return True


def solve(mat, rhs):
    """Exact Gauss-Jordan on a small square system."""
    n = len(mat)
    a = [list(map(Q, r)) + [Q(v)] for r, v in zip(mat, rhs)]
    for c in range(n):
        piv = next((r for r in range(c, n) if a[r][c] != 0), None)
        require(piv is not None, "singular interpolation system")
        a[c], a[piv] = a[piv], a[c]
        inv = Q(a[c][c].denominator, a[c][c].numerator)
        a[c] = [x * inv for x in a[c]]
        for r in range(n):
            if r != c and a[r][c] != 0:
                f = a[r][c]
                a[r] = [x - f * y for x, y in zip(a[r], a[c])]
    return [a[r][n] for r in range(n)]


def inv(x):
    x = Q(x)
    require(x != 0, "division by zero")
    return Q(x.denominator, x.numerator)


def locality_constants(n):
    """sup of 2(4-3S+2z)+9z/4 and 6(1-S+z) over S >= max(4/n, 2z), z >= 0.
    Both are decreasing in S, so S = max(4/n, 2z); piecewise affine in z with
    breakpoint z = 2/n; slopes checked so the max sits at the breakpoint."""
    zb = Q(2, n)
    def c3(z):
        S = max(Q(4, n), 2 * z)
        return 2 * (4 - 3 * S + 2 * z) + Q(9, 4) * z
    def c4(z):
        S = max(Q(4, n), 2 * z)
        return 6 * (1 - S + z)
    # left piece slope (S fixed): c3: 4+9/4 > 0, c4: 6 > 0; right piece (S=2z): c3: -12+4+9/4 < 0, c4: -6 < 0
    require(c3(zb) > c3(0) and c3(zb) > c3(1), "C3 shape")
    require(c4(zb) > c4(0) and c4(zb) > c4(1), "C4 shape")
    return c3(zb), c4(zb)


def hs_norm_bound_ok(n, D):
    """||H^2||^2 <= 1 + (sqrt8 + 2/sqrt3)^2 + C4^2 <= D^2, exactly.
    (sqrt8+2/sqrt3)^2 = 28/3 + 4 sqrt(8/3); use sqrt(8/3) <= 1633/1000."""
    require(Q(8, 3) <= Q(1633, 1000) ** 2, "sqrt bound")
    lhs = 1 + Q(28, 3) + 4 * Q(1633, 1000) + locality_constants(n)[1]
    return lhs <= D * D


# --------------------------------------------------------------- detect rows
def detect_check(n, K0, dual):
    require(n % 2 == 1 and n >= 9, "odd n >= 9")
    N = n - 1
    h = Q(2 ** (n - 2), K0)
    require(h >= 1, "h >= 1 needed by the -N term and the 2h-1 sums")
    require(h <= Q(6, 5), "density window used by the candidate")
    MN = macwilliams(N, 4)
    lam = [(-1) ** i * MN[1][i] for i in range(N + 1)]  # weight-one N-site shadow
    require(lam[0] == 3 * N and all(lam[i] == (-1) ** i * (3 * N - 4 * i) for i in range(N + 1)),
            "lambda")
    f = [lam[i] + N for i in range(N + 1)]
    B, C = dual["edge"], dual["energy"]
    require(B > 0 and C > 0, "B,C > 0")
    P = [None] + [dual["price%d" % i] for i in range(1, N + 1)]
    blocks = []
    for i in range(1, N + 1):
        if i % 2:
            g = [[P[i], Q(f[i])], [Q(f[i]), C - f[i]]]
        else:
            g = [[B, Q(f[i])], [Q(f[i]), P[i]]]
            require(C - f[i] >= 0, "C >= f_i (even)")
        require(is_psd(g), "shell Gram block %d" % i)
        blocks.append(g)
    # Proven per-site/summed shadow upper bound, as a linear form in (1, a_1..a_n):
    #   0 <= Lform(a).  Lform[0] is the constant.
    Lf = [Q(0)] * (n + 1)
    Lf[0] = n * lam[0] * (h - 1) ** 2
    for i in range(1, N + 1):
        Lf[i] += (n - i) * lam[i]
    Lf[1] += N * (3 * h - 2) + (B + C) * (2 * h - 1)
    for i in range(1, N + 1):
        if i % 2:
            Lf[i] += (n - i) * P[i]
        else:
            Lf[i + 1] += (i + 1) * P[i]
    # Constraint forms (value zero on every rank-K0 distance-2 code):
    #   C0 = sum_{i>=0} a_i - 4h ;  C1 = sum i a_i - 3nh + h a_1 ;  E = 1 + sum (-1)^i a_i (= e >= 0)
    C0 = [1 - 4 * h] + [Q(1)] * n
    C1 = [-3 * n * h] + [Q(i) for i in range(1, n + 1)]
    C1[1] += h
    E = [Q(1)] + [Q((-1) ** i) for i in range(1, n + 1)]
    # Find mu0, mu1, gamma with  Lf + mu0 C0 + mu1 C1 + gamma E = b - sum psi_i a_i
    # and psi_2 = psi_N = psi_n = 0  (coefficient of a_i is -psi_i).
    rows = [[C0[i], C1[i], E[i]] for i in (2, N, n)]
    rhs = [-Lf[i] for i in (2, N, n)]
    mu0, mu1, gamma = solve(rows, rhs)
    comb = [Lf[i] + mu0 * C0[i] + mu1 * C1[i] + gamma * E[i] for i in range(n + 1)]
    b = comb[0]
    psi = [None] + [-comb[i] for i in range(1, n + 1)]
    require(dual["spin"] == gamma and gamma > 0, "spin multiplier must equal derived gamma")
    require(all(x >= 0 for x in psi[1:]), "psi >= 0")
    # cross-check b against the closed form (independent algebra).
    require(b == 3 * N * n * h * h - (3 * N * N + 15 * N - 4) * h + 8 * N, "b closed form")
    return dict(N=N, h=h, b=b, psi=psi, gamma=gamma, blocks=blocks)


def moment_check(n, sh, dual):
    N, h, b, psi, g = sh["N"], sh["h"], sh["b"], sh["psi"], sh["gamma"]
    c = N - 2
    t = (N - 1) * h - N
    require(t > 0 and b > 0, "t > 0, b > 0")
    ci = [None] + [n - i - (1 if i % 2 == 0 else 0) - (h if i == 1 else 0) for i in range(1, n + 1)]
    require(ci[2] == c and ci[N] == 0 and ci[n] == 0, "c_i structure")
    rho, sigma = dual["even"], dual["odd"]
    require(2 * g >= 8, "e/2 <= gamma e/8")
    require(psi[2] == 0, "psi_2 = 0")
    require(psi[4] == 8 * ci[4] and ci[4] > 0, "psi_4 = 8 c_4")
    for i in range(1, n + 1):
        if i == 2:
            continue
        rate = sigma if i % 2 else rho
        require(ci[i] >= 0 and 8 * ci[i] <= psi[i], "8 c_i <= psi_i")
        require(ci[i] * ci[i] <= rate * psi[i], "c_i^2 <= rate psi_i")
    A = (t - b * Q(1, 8)) * inv(c)
    u = dual["root"]
    require(u > 0 and u * u <= A, "0 < u^2 <= A")
    C3sq, C4sq = locality_constants(n)
    D = Q(5)
    require(hs_norm_bound_ok(n, D), "D = 5")
    v, w = dual["cubic"], dual["quartic"]
    require(v > 0 and w > 0, "tangent points")
    I0 = 1 - (C3sq * t * inv(c) + v * v) * inv(2 * v) - w * Q(1, 2)
    I1 = C4sq * inv(2 * w * psi[4]) - C3sq * inv(16 * c * v)
    require(I1 >= 0, "I1 >= 0")
    require(c * (I0 - I1 * b) > t, "cL > t")
    p, r, l, L0, mu = (dual[k] for k in ("p", "r", "lambda", "tangent", "budget"))
    require(p >= r > 0 and l > 0, "Young weights")
    M = 2 * c * u + 2 * p * L0 - 2 * (p + r) * h - h * inv(l * g)
    require(M > 0, "M > 0")
    require(mu >= sigma * inv(r) and mu >= rho * inv(p) + M * I1 and mu > l, "mu")
    k = (p - r) * h * D
    G_closed = M * I0 - 2 * t * u + p * (A - L0 * L0) - mu * b - k * k * inv((mu - l) * g)

    # Second route: add certified nonnegative forms in formal coordinates
    # [1, L, L2, X, Y, x, y, e, s] (s = sqrt e). Each entry is a form F with F >= 0.
    keys = ["1", "L", "L2", "X", "Y", "x", "y", "e", "s"]
    def form(**kw):
        return {kk: Q(kw.get(kk, 0)) for kk in keys}
    tab = []
    # (10)x2 with Young: pX + rY + rho x/p + sigma y/r + l g e + hL/(l g) - 2(cL-t)u >= 0
    tab.append((1, form(**{"X": p, "Y": r, "x": rho * inv(p), "y": sigma * inv(r), "e": l * g,
                           "L": h * inv(l * g) - 2 * c * u, "1": 2 * t * u})))
    # (9a): 4hL - A - L2 - X - Y >= 0 (weight r); (9b): 2hL + 2hD s - A - L2 - X >= 0 (weight p-r)
    tab.append((r, form(L=4 * h, **{"1": -A, "L2": -1, "X": -1, "Y": -1})))
    tab.append((p - r, form(L=2 * h, s=2 * h * D, **{"1": -A, "L2": -1, "X": -1})))
    # tangent: L2 - 2 L0 L + L0^2 >= 0 (weight p)
    tab.append((p, form(L2=1, L=-2 * L0, **{"1": L0 * L0})))
    # (8): L - I0 + I1 x >= 0 (weight M)
    tab.append((M, form(L=1, x=I1, **{"1": -I0})))
    # (4)+(6): b - x - y - g e >= 0 (weight mu)
    tab.append((mu, form(x=-1, y=-1, e=-g, **{"1": b})))
    # slack: x >= 0, y >= 0 with weights to cancel
    acc = form()
    for wgt, fm in tab:
        require(wgt >= 0, "negative weight")
        for kk in keys:
            acc[kk] += wgt * fm[kk]
    require(acc["L"] == 0 and acc["L2"] == 0 and acc["X"] == 0 and acc["Y"] == 0,
            "formal cancellation L, L2, X, Y")
    require(acc["x"] <= 0 and acc["y"] <= 0, "x,y slack sign")
    # acc = const + ax x + ay y + ae e + as s >= 0 with ax, ay <= 0 -> drop them (x,y>=0).
    require(acc["e"] < 0, "e coefficient negative")
    # maximise ae e + as s over s >= 0: <= as^2 / (-4 ae)
    G_route = -(acc["1"] + acc["s"] * acc["s"] * inv(-4 * acc["e"]))
    require(G_route == G_closed, "two routes for G disagree")
    blocks = list(sh["blocks"])
    for z in (p, r, l * g):
        blocks.append([[z, Q(-1)], [Q(-1), inv(z)]])
    for z in (v, w):
        blocks.append([[inv(2 * z), Q(-1, 2)], [Q(-1, 2), z * Q(1, 2)]])
    blocks.append([[p, -p * L0], [-p * L0, p * L0 * L0]])
    blocks.append([[(mu - l) * g, -k], [-k, k * k * inv((mu - l) * g)]])
    for bl in blocks:
        require(is_psd(bl), "moment Gram")
    return G_closed, blocks


def lp_check(n, K0, d, dual):
    M = macwilliams(n, 4)
    S = [[(-1) ** i * M[j][i] for i in range(n + 1)] for j in range(n + 1)]
    eta = dual["spin"]
    nus = [dual["reverse%d" % j] for j in range(d)]
    require(eta >= 0, "shadow multiplier >= 0")
    v = [eta * S[d - 2][i] - sum(nus[j] * (K0 * M[j][i] - (2 ** n if i == j else 0))
                                 for j in range(d)) for i in range(n + 1)]
    require(all(v[i] <= 0 for i in range(1, n + 1)), "v_i <= 0 for i >= 1")
    require(v[0] < 0, "v_0 < 0")
    gram = [[Q(-v[i]) if i == j else Q(0) for j in range(1, n + 1)] for i in range(1, n + 1)]
    require(is_psd(gram), "diag Gram")
    return -v[0], [gram]


def ame_check(n, d, q, dual):
    require(n % 2 == 0 and d == n // 2 + 1, "AME parameters")
    wgt = dual["weight"]
    require(wgt > 0, "weight > 0")
    val = ame_value(n, q)
    require(val < 0, "two-copy value negative")
    blocks = []
    for a in range(q):
        for bb in range(a):
            blocks.append([[Q(1), Q(-1)], [Q(-1), Q(1)]])
    for bl in blocks:
        require(is_psd(bl), "local block")
    return -wgt * val, blocks


def check(name, kind, n, K0, d, q, path):
    raw, doc = load(path)
    require(type(doc) is dict, "top-level object")
    require(set(doc) == {"schema", "theorem", "method", "dual", "blocks", "U", "gap"}, "top keys")
    th = doc["theorem"]
    require(type(th) is dict and set(th) == {"n", "K", "d", "q", "scope"}, "theorem keys")
    for kk, vv in (("n", n), ("K", K0), ("d", d), ("q", q)):
        require(type(th[kk]) is int and th[kk] == vv, "theorem " + kk)
    require(th["scope"] == ("pure-state" if kind == "ame" else "general"), "scope")
    require(frac(doc["U"]) == K0 - 1, "U = K0 - 1")
    require(type(doc["dual"]) is dict, "dual")
    dual = {k: frac(v) for k, v in doc["dual"].items()}
    require(all(x >= 0 for x in dual.values()), "nonnegative dual")
    if kind == "detect":
        N = n - 1
        base = {"spin", "energy", "edge"} | {"price%d" % i for i in range(1, N + 1)}
        mom = {"even", "odd", "root", "cubic", "quartic", "p", "r", "lambda", "tangent", "budget"}
        if set(dual) == base:
            sh = detect_check(n, K0, dual)
            require(sh["b"] < 0, "shell contradiction needs b < 0")
            G, blocks, route = -sh["b"], sh["blocks"], "shell"
        else:
            require(set(dual) == base | mom, "detect dual keys")
            sh = detect_check(n, K0, dual)
            G, blocks = moment_check(n, sh, dual)
            route = "moment"
    elif kind == "lp":
        require(set(dual) == {"reverse%d" % j for j in range(d)} | {"spin"}, "lp keys")
        G, blocks = lp_check(n, K0, d, dual)
        route = "lp"
    else:
        require(set(dual) == {"weight"}, "ame keys")
        G, blocks = ame_check(n, d, q, dual)
        route = "two-copy"
    require(G > 0, "strict contradiction")
    require(frac(doc["gap"]) == G, "stated gap differs from recomputed gap")
    cb = doc["blocks"]
    require(type(cb) is list and len(cb) == len(blocks), "block count")
    for i, (got, mine) in enumerate(zip(cb, blocks)):
        require(type(got) is dict and set(got) == {"index", "gram"}, "block keys")
        require(type(got["index"]) is int and got["index"] == i, "block index")
        gm = [[frac(x) for x in row] for row in got["gram"]]
        require(gm == mine, "certificate block %d differs from rederived block" % i)
        require(is_psd(gm), "certificate block PSD")
    return route, G, len(blocks), hashlib.sha256(raw).hexdigest()


def main():
    cert_dir = sys.argv[1] if len(sys.argv) > 1 else DEFAULT_DIR
    self_tests()
    print("SELFTEST PASS macwilliams-involution shadow-bruteforce(n<=5) ame-subsets(n<=8) ldl locality")
    ok = 0
    for name, kind, n, K0, d, q in CLAIMS:
        try:
            route, G, nb, digest = check(name, kind, n, K0, d, q, cert_dir + "/" + name + ".json")
        except Reject as exc:
            print("FAIL", name, exc)
            continue
        ok += 1
        num, den = G.numerator, G.denominator
        approx = num * 10 ** 9 // den
        print("PASS %s route=%s n=%d K0=%d d=%d q=%d U=%d blocks=%d G>0 floor(1e9*G)=%d "
              "G_digits=%d/%d cert_sha256=%s" % (name, route, n, K0, d, q, K0 - 1, nb, approx,
                                                 len(str(num)), len(str(den)), digest[:16]))
    print("SUMMARY %d/%d certificates independently verified" % (ok, len(CLAIMS)))
    if ok != len(CLAIMS):
        sys.exit(1)


if __name__ == "__main__":
    main()
