#!/usr/bin/env python3
"""Exact arithmetic verifier for the constant-weight bound A(27,6,11) <= 65719.

Proves from first principles, in exact rational arithmetic (stdlib int,
fractions.Fraction and math.comb only; no floats, no true-division operator, no
assert statements), that no binary constant-weight code of length 27, weight
11 and minimum Hamming distance 6 has 65720 or more words:

    A(27,6,11) <= 65719,

improving the tabulated value 66078 by 359 and the single-set baseline 65756
by 37.  At size M = 65720 the necessary integer-variance inequality fails by
exactly 531063658125/1156 > 0.

Pipeline, every step re-derived here rather than imported:

  1. Johnson scheme J(27,11) eigenvalues E_s(j), the closed form of
     v_s = E_s(0), orthogonality, and exact positive scaled idempotence of
     the Delsarte kernels, hence D_j >= 0 for every code.
  2. The h-function eigenvalue identity, brute-forced on small schemes.
  3. An explicit nonnegative dual vector y with sum 66078 whose rows give
     sum_j y_j D_j = 66079 - M, hence the LP ceiling M <= 66079.
  4. Two counting expansions (one 8-set S, and an ordered disjoint pair
     (S,T)) with coefficients f_j, g_j, brute-forced on small schemes and
     verified as 24 exact identities at (27,11,8).
  5. The combined multiplier t = 19/68, proven to be the unique global
     minimizer of the max ratio H(t) = max_j (f_j + t g_j)/y_j, with
     H(19/68) = 800/86411 tied at j = 1, 2.
  6. The integer variance floor Var(Z) >= r(1-r) and the resulting necessary
     condition; every size M in [65720, 66079] violates it, the first
     violation is exactly M = 65720 with deficit 531063658125/1156, and
     t = 0 gives the single-set baseline 65756.
  7. A scan of all 7807 reduced multipliers p/q in [0,1] with q <= 160:
     none certifies a bound below 65719.

Recomputes canonical certificate bytes and compares them with the existing
file. Any command-line argument is refused with exit status 2.
"""
import ast
import hashlib
import json
import os
import sys
from fractions import Fraction
from math import comb, gcd, isqrt

# ---------------------------------------------------------------------------
# pinned certificate data (every entry is re-derived and cross-checked below)
# ---------------------------------------------------------------------------
N, W, K, DMIN = 27, 11, 8, 6
DELTA = DMIN // 2                         # minimum Johnson distance
CTEST = comb(N, K)                        # C(27,8) = 2220075 eight-subsets
LPAIR = comb(N - K, K)                    # C(19,8) = 75582 disjoint partners
WORDS = comb(N, W)                        # C(27,11) = 13037895 words
MEAN_NUM = comb(W, K)                     # C(11,8) = 165 test sets per word
CITED = 66078                             # published upper bound
LP_CAP = 66079                            # Delsarte LP ceiling from the dual
RECORD = 65719                            # combined bound
PRIOR = 65756                             # single-set baseline
T = Fraction(19, 68)                      # combined multiplier
H_CLAIM = Fraction(800, 86411)            # max ratio at t = 19/68
H0_CLAIM = Fraction(160, 15249)           # max ratio at t = 0
H_TEXT = "800/86411"
DEF_CLAIM = Fraction(531063658125, 1156)   # deficit at M = 65720
DEF_TEXT = "531063658125/1156"
GAP65719_CLAIM = Fraction(-180924915600, 289)
GAP0_PRIOR_CLAIM = Fraction(-1137549600)
FIRST_EXCL = 65720                        # first size excluded at t = 19/68
FIRST_EXCL0 = 65757                       # first size excluded at t = 0
RANGE_COUNT = 360                         # sizes in [65720, 66079]
RANGE_COUNT0 = 323                        # sizes in [65757, 66079]
ORTH_COUNT = 144                          # orthogonality identities
SCAN_Q = 160                              # nearby-scan denominator radius
SCAN_COUNT = 7807                         # reduced p/q in [0,1] with q <= 160
SCAN_BEST = 65719                         # best bound in the scan
SCAN_TIES = 48                            # multipliers tying at the best bound
SCAN_WORST = 65798                        # worst bound in the scan
SCAN_WORST_T = "1"
THEOREM_TEXT = "A(27,6,11) <= 65719"
V_CLAIM = [1, 176, 6600, 92400, 600600, 2018016, 3699696, 3775200, 2123550,
           629200, 88088, 4368]
P_CLAIM = [0, 0, 0, 0, 0, 20, 150, 642, 2057, 5481, 12825, 27225]
SLOPE1_CLAIM = Fraction(-1280, 289731)
SLOPE2_CLAIM = Fraction(140, 96577)
DUAL = [Fraction(0), Fraction(1768, 95), Fraction(15232, 95), Fraction(16016, 19),
        Fraction(56875, 19), Fraction(141960, 19), Fraction(248768, 19),
        Fraction(289432, 19), Fraction(180895, 19), Fraction(0), Fraction(0),
        Fraction(16744)]

PROGRAMS = ("verify_a27_6_11.py", "independent_checks.py",
            "mutate_a27_6_11.py", "run_r4.py", "probe_release.py")
TOP_ALLOWED = {
    "verify_a27_6_11.py": {"ast", "hashlib", "json", "os", "sys", "fractions", "math"},
    "independent_checks.py": {"hashlib", "itertools", "sys"},
    "mutate_a27_6_11.py": {"ast", "concurrent", "hashlib", "os", "re", "subprocess", "sys"},
    "run_r4.py": {"argparse", "concurrent", "contextlib", "hashlib", "io", "json",
                  "os", "re", "runpy", "stat", "subprocess", "sys"},
    "probe_release.py": {"concurrent", "json", "os", "pathlib", "runpy", "shutil",
                         "subprocess", "sys", "tempfile"},
}
FROM_ALLOWED = {
    "verify_a27_6_11.py": {"fractions": {"Fraction"}, "math": {"comb", "gcd", "isqrt"}},
    "independent_checks.py": {},
    "mutate_a27_6_11.py": {},
    "run_r4.py": {},
    "probe_release.py": {},
}
FORBIDDEN_NAMES = {"float", "complex", "eval", "exec", "compile", "__import__",
                   "breakpoint", "input"}
CHECK_NAMES = ("source_lint", "target_parameters", "johnson_basics", "orthogonality",
               "target_psd", "eigenidentity_small",
               "dual_feasibility", "counting_small", "expansion_identities", "multiplier",
               "variance_floor", "exclusion", "prior_bound", "nearby_scan", "claims")

_THIS = globals().get("__file__") or "."
HERE = os.path.dirname(os.path.abspath(_THIS))
CERTIFICATE = "a27_6_11_certificates.json"
SEMANTIC_FAILURE = 3
NOTES = {}


class VerificationError(Exception):
    def __init__(self, check, msg):
        super().__init__(msg)
        self.check = check
        self.msg = msg


def require(cond, check, msg):
    if not cond:
        raise VerificationError(check, msg)


def note(key, value):
    NOTES[key] = value


# ---------------------------------------------------------------------------
# exact rational helpers (no true-division operator anywhere in this file)
# ---------------------------------------------------------------------------
def fr(num, den=1):
    return Fraction(num, den)


def over(x, d):
    """exact quotient of a Fraction by a positive integer"""
    return x * fr(1, d)


def divf(x, y):
    """exact quotient of two nonzero Fractions"""
    return x * fr(y.denominator, y.numerator)


def neg1(e):
    return -1 if e % 2 else 1


def fstr(x):
    if x.denominator == 1:
        return str(x.numerator)
    return str(x.numerator) + "/" + str(x.denominator)


def choose(a, b):
    if b < 0 or b > a:
        return 0
    return comb(a, b)


def eberlein(s, j, n=N, w=W):
    """eigenvalue of the distance-s graph of J(n,w) on eigenspace j"""
    total = 0
    for i in range(s + 1):
        total += neg1(i) * choose(j, i) * choose(w - j, s - i) * choose(n - w - j, s - i)
    return total


VS = [eberlein(s, 0) for s in range(W + 1)]


def f_gen(j, n, w, k):
    """expansion coefficient of the one-test-set second moment"""
    num = comb(w - j, k - j) * comb(n - k - j, w - k) * (comb(n, j) - choose(n, j - 1))
    return fr(num, comb(n, w))


def g_gen(j, n, w, k):
    """expansion coefficient of the disjoint-pair cross moment"""
    return f_gen(j, n, w, k) * fr(neg1(j) * comb(k, j), comb(n - k, j))


def p_gen(s, n, w, k):
    """ordered disjoint test pairs inside a word pair at distance s"""
    total = 0
    for i in range(k + 1):
        total += choose(w - s, i) * choose(s, k - i) * choose(w - i, k)
    return total


def combined_h(t):
    """max over j = 1..K of (f_j + t g_j)/y_j at the target parameters"""
    best = None
    for j in range(1, K + 1):
        r = divf(f_gen(j, N, W, K) + t * g_gen(j, N, W, K), DUAL[j])
        if best is None or r > best:
            best = r
    return best


def gap_value(m, t, h):
    """necessary-condition gap at size m: positive means size m is excluded"""
    p, q = t.numerator, t.denominator
    a = (MEAN_NUM * m) % CTEST
    b = (2 * MEAN_NUM * m) % CTEST
    floor_part = fr(q - p, q) * a * (CTEST - a) + fr(p, 2 * q) * b * (CTEST - b)
    rhs = h * CTEST * m * (LP_CAP - m)
    return floor_part - rhs


# ---------------------------------------------------------------------------
# source hygiene (shared with run_r4.py through runpy)
# ---------------------------------------------------------------------------
def hygiene(source, top_allowed, from_allowed):
    """static audit of one program source; every counter must stay 0"""
    found = {"bare_assert": 0, "true_division": 0, "inexact_literal": 0,
             "unsafe_power": 0, "forbidden_name": 0, "forbidden_import": 0}
    for node in ast.walk(ast.parse(source)):
        if isinstance(node, ast.Assert):
            found["bare_assert"] += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            found["true_division"] += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            found["unsafe_power"] += 1
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, (ast.Div, ast.Pow)):
            found["true_division" if isinstance(node.op, ast.Div) else "unsafe_power"] += 1
        elif isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            found["inexact_literal"] += 1
        elif isinstance(node, ast.Name) and node.id in FORBIDDEN_NAMES:
            found["forbidden_name"] += 1
        elif isinstance(node, ast.Attribute) and node.attr in FORBIDDEN_NAMES:
            found["forbidden_name"] += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] not in top_allowed:
                    found["forbidden_import"] += 1
        elif isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".")[0]
            if node.level != 0 or mod not in top_allowed:
                found["forbidden_import"] += len(node.names)
            else:
                allowed_names = from_allowed.get(mod)
                if allowed_names is not None:
                    for alias in node.names:
                        if alias.name not in allowed_names:
                            found["forbidden_import"] += 1
    return found


def program_source(name):
    """text of one package program; the mutation runner injects our own text"""
    if name == PROGRAMS[0]:
        injected = globals().get("__verifier_source__")
        if injected is not None:
            return injected
    with open(os.path.join(HERE, name), "r", encoding="utf-8") as handle:
        return handle.read()


# ---------------------------------------------------------------------------
# checks (run in order, fail fast; each prints one deterministic ok line)
# ---------------------------------------------------------------------------
def source_lint():
    for name in PROGRAMS:
        found = hygiene(program_source(name), TOP_ALLOWED[name], FROM_ALLOWED[name])
        require(not any(found.values()), "source_lint", name + " " + repr(found))
    print("source_lint ok: %d programs, 0 asserts, 0 true-division operators, 0 floats, 0 powers"
          % len(PROGRAMS))


def target_parameters():
    require((N, DMIN, W, K) == (27, 6, 11, 8), "target_parameters", "target tuple")
    require(2 * DELTA == DMIN, "target_parameters", "Hamming to Johnson distance")
    print("target_parameters ok: n=27 d=6 w=11 k=8, minimum Johnson distance 3")


def johnson_basics():
    for s in range(W + 1):
        require(VS[s] == comb(W, s) * comb(N - W, s), "johnson_basics",
                "v_%d closed form" % s)
    require(VS == V_CLAIM, "johnson_basics", "v_s table")
    require(sum(VS) == WORDS, "johnson_basics", "total word count")
    require(VS[0] == 1, "johnson_basics", "v_0")
    for j in range(W + 1):
        require(eberlein(0, j) == 1, "johnson_basics", "E_0(%d)" % j)
    note("v_s", VS)
    print("johnson_basics ok: 12 distances, v_s = C(11,s)C(16,s), %d words" % WORDS)


def orthogonality():
    count = 0
    for j in range(W + 1):
        for jp in range(W + 1):
            total = fr(0)
            for s in range(W + 1):
                total += over(fr(eberlein(s, j) * eberlein(s, jp)), VS[s])
            if j == jp:
                mult = comb(N, j) - choose(N, j - 1)
                require(total == fr(WORDS, mult), "orthogonality",
                        "diagonal j=%d" % j)
                require(total > 0, "orthogonality", "positive diagonal j=%d" % j)
            else:
                require(total == 0, "orthogonality", "off-diagonal j=%d,%d" % (j, jp))
            count += 1
    require(count == ORTH_COUNT, "orthogonality", "identity count")
    print("orthogonality ok: %d identities" % count)


def target_psd():
    # A word Z takes u, a, b, d points from the four regions of a pair X,Y.
    # These are the coefficients of the distance kernels in their products.
    products = []
    for s in range(W + 1):
        counts = [[0] * (W + 1) for _ in range(W + 1)]
        for u in range(W - s + 1):
            for a in range(s + 1):
                for b in range(s + 1):
                    d = W - u - a - b
                    ways = (comb(W - s, u) * comb(s, a) * comb(s, b)
                            * choose(N - W - s, d))
                    counts[W - u - a][W - u - b] += ways
        require(sum(map(sum, counts)) == WORDS, "target_psd", "word count s=%d" % s)
        products.append(counts)
    checked = 0
    for j in range(W + 1):
        kernel = [fr(eberlein(s, j), VS[s]) for s in range(W + 1)]
        scale = fr(WORDS, comb(N, j) - choose(N, j - 1))
        require(scale > 0, "target_psd", "positive scalar j=%d" % j)
        for s, counts in enumerate(products):
            value = sum(counts[a][b] * kernel[a] * kernel[b]
                        for a in range(W + 1) for b in range(W + 1) if counts[a][b])
            require(value == scale * kernel[s], "target_psd", "kernel square j=%d s=%d" % (j, s))
            checked += 1
    require(checked == 144, "target_psd", "kernel identity count")
    note("kernel_square_identities", checked)
    print("target_psd ok: %d scaled idempotence identities, all Delsarte kernels PSD" % checked)


def eigenidentity_small():
    schemes = ((6, 3), (7, 3), (7, 4), (8, 4), (9, 4), (9, 5))
    checked = 0
    for (n, w) in schemes:
        words = [x for x in range(1 << n) if x.bit_count() == w]
        for j in range(1, min(w, n - w) + 1):
            pairs = tuple((i, j + i) for i in range(j))

            def hfunc(y, pairs=pairs):
                r = 1
                for (a, b) in pairs:
                    r *= ((y >> a) & 1) - ((y >> b) & 1)
                return r

            x0 = next(x for x in words if hfunc(x))
            hx = hfunc(x0)
            require(hx != 0, "eigenidentity_small", "nonzero h evaluation")
            for s in range(min(w, n - w) + 1):
                total = 0
                for y in words:
                    if (x0 & ~y).bit_count() == s:
                        total += hfunc(y)
                require(total == eberlein(s, j, n, w) * hx, "eigenidentity_small",
                        "n=%d w=%d j=%d s=%d" % (n, w, j, s))
                checked += 1
    print("eigenidentity_small ok: %d nonzero h-function evaluations on %d small schemes"
          % (checked, len(schemes)))


def dual_feasibility():
    require(len(DUAL) == W + 1, "dual_feasibility", "vector length")
    require(DUAL[0] == 0, "dual_feasibility", "y_0")
    for j in range(1, W + 1):
        require(DUAL[j] >= 0, "dual_feasibility", "nonnegative y_%d" % j)
    for j in range(1, K + 1):
        require(DUAL[j] > 0, "dual_feasibility", "positive y_%d" % j)
    total = fr(0)
    for j in range(1, W + 1):
        total += DUAL[j]
    require(total == fr(CITED), "dual_feasibility", "multiplier sum")
    for s in range(DELTA, W + 1):
        row = fr(VS[s])
        for j in range(1, W + 1):
            row += DUAL[j] * eberlein(s, j)
        require(row == 0, "dual_feasibility", "dual row s=%d" % s)
    coeffs = []
    for s in range(W + 1):
        c = fr(0)
        for j in range(1, W + 1):
            c += over(DUAL[j] * eberlein(s, j), VS[s])
        coeffs.append(c)
    require(coeffs[0] == fr(CITED), "dual_feasibility", "coefficient s=0")
    for s in range(DELTA, W + 1):
        require(coeffs[s] == fr(-1), "dual_feasibility", "coefficient s=%d" % s)
    note("dual", [fstr(x) for x in DUAL])
    note("dual_coeffs", [fstr(x) for x in coeffs])
    print("dual_feasibility ok: 11 nonnegative multipliers, sum %d, LP ceiling %d"
          % (CITED, LP_CAP))


def counting_small():
    sets = ((7, 3, 2), (8, 4, 2), (9, 4, 3), (10, 5, 2), (9, 3, 3), (10, 4, 3))
    for (n, w, k) in sets:
        words = [x for x in range(1 << n) if x.bit_count() == w]
        tests = [x for x in range(1 << n) if x.bit_count() == k]
        ntest = len(tests)
        lp = comb(n - k, k)
        vs = [eberlein(s, 0, n, w) for s in range(w + 1)]
        fs = [f_gen(j, n, w, k) for j in range(k + 1)]
        gs = [g_gen(j, n, w, k) for j in range(k + 1)]
        for s in range(w + 1):
            lhs = fr(0)
            for j in range(k + 1):
                lhs += fs[j] * eberlein(s, j, n, w)
            require(lhs == fr(vs[s] * choose(w - s, k)), "counting_small",
                    "f identity n=%d w=%d k=%d s=%d" % (n, w, k, s))
            lhs2 = fr(0)
            for j in range(k + 1):
                lhs2 += gs[j] * eberlein(s, j, n, w)
            require(lhs2 * lp == fr(vs[s] * p_gen(s, n, w, k)), "counting_small",
                    "g identity n=%d w=%d k=%d s=%d" % (n, w, k, s))
        x0 = words[0]
        inside = [b for b in range(n) if (x0 >> b) & 1]
        outside = [b for b in range(n) if not (x0 >> b) & 1]
        for s in range(w + 1):
            if s > len(outside):
                continue
            y0 = x0
            for b in inside[:s]:
                y0 &= ~(1 << b)
            for b in outside[:s]:
                y0 |= 1 << b
            require((x0 & ~y0).bit_count() == s, "counting_small", "pair distance")
            cnt = 0
            for S in tests:
                if S & ~x0:
                    continue
                for T in tests:
                    if not (T & ~y0) and not (S & T):
                        cnt += 1
            require(cnt == p_gen(s, n, w, k), "counting_small",
                    "P_%d enumeration n=%d w=%d k=%d" % (s, n, w, k))
        for trial in range(2):
            mod = 3 + trial
            code = [x for i, x in enumerate(words) if i % mod != 0]
            require(1 < len(code) < len(words), "counting_small", "code size")
            m = len(code)
            B = [0] * (w + 1)
            for x in code:
                for y in code:
                    B[(x & ~y).bit_count()] += 1
            D = []
            for j in range(w + 1):
                d = fr(0)
                for s in range(w + 1):
                    d += fr(eberlein(s, j, n, w) * B[s], m * vs[s])
                D.append(d)
            contain = []
            for S in tests:
                c = 0
                for x in code:
                    if not (S & ~x):
                        c += 1
                contain.append(c)
            ex2 = fr(0)
            for c in contain:
                ex2 += fr(c * c, ntest)
            fexp = fr(0)
            for j in range(k + 1):
                fexp += fs[j] * D[j]
            require(ex2 == over(fexp * m, ntest), "counting_small",
                    "E[X^2] n=%d w=%d k=%d trial=%d" % (n, w, k, trial))
            exy = fr(0)
            npairs = 0
            for i1 in range(ntest):
                for i2 in range(ntest):
                    if not (tests[i1] & tests[i2]):
                        exy += fr(contain[i1] * contain[i2])
                        npairs += 1
            require(npairs == ntest * lp, "counting_small", "disjoint pair count")
            gexp = fr(0)
            for j in range(k + 1):
                gexp += gs[j] * D[j]
            require(over(exy, ntest * lp) == over(gexp * m, ntest), "counting_small",
                    "E[XY] n=%d w=%d k=%d trial=%d" % (n, w, k, trial))
    print("counting_small ok: f/g/P formulas brute-forced on %d small schemes" % len(sets))


def expansion_identities():
    fs = [f_gen(j, N, W, K) for j in range(K + 1)]
    gs = [g_gen(j, N, W, K) for j in range(K + 1)]
    require(fs[0] == fr(MEAN_NUM * MEAN_NUM, CTEST), "expansion_identities", "f_0")
    require(gs[0] == fs[0], "expansion_identities", "g_0")
    ps = []
    for s in range(W + 1):
        lhs = fr(0)
        for j in range(K + 1):
            lhs += fs[j] * eberlein(s, j)
        require(lhs == fr(VS[s] * choose(W - s, K)), "expansion_identities",
                "f identity s=%d" % s)
        lhs2 = fr(0)
        for j in range(K + 1):
            lhs2 += gs[j] * eberlein(s, j)
        p = p_gen(s, N, W, K)
        ps.append(p)
        require(lhs2 * LPAIR == fr(VS[s] * p), "expansion_identities",
                "g identity s=%d" % s)
    require(ps == P_CLAIM, "expansion_identities", "P_s table")
    note("f_j", [fstr(x) for x in fs])
    note("g_j", [fstr(x) for x in gs])
    note("P_s", ps)
    print("expansion_identities ok: 24 identities at (27,11,8), f_0 = g_0 = 165^2/C(27,8)")


def multiplier():
    t = T
    ratios = []
    slopes = []
    for j in range(1, K + 1):
        ratios.append(divf(f_gen(j, N, W, K) + t * g_gen(j, N, W, K), DUAL[j]))
        slopes.append(divf(g_gen(j, N, W, K), DUAL[j]))
    h = max(ratios)
    require(h == H_CLAIM, "multiplier", "H value")
    require(ratios[0] == h and ratios[1] == h, "multiplier", "tie at j=1,2")
    for j in range(2, K):
        require(ratios[j] < h, "multiplier", "strict below at j=%d" % (j + 1))
    require(slopes[0] == SLOPE1_CLAIM, "multiplier", "slope j=1")
    require(slopes[1] == SLOPE2_CLAIM, "multiplier", "slope j=2")
    require(slopes[0] < 0 < slopes[1], "multiplier", "slope signs")
    for tp in (fr(0), fr(1, 4), fr(1, 3), fr(1, 2), fr(1), fr(9, 10)):
        for j in range(1, K + 1):
            lhs = divf(f_gen(j, N, W, K) + tp * g_gen(j, N, W, K), DUAL[j])
            rhs = ratios[j - 1] + (tp - t) * slopes[j - 1]
            require(lhs == rhs, "multiplier", "linearity j=%d" % j)
        if tp < t:
            require(divf(f_gen(1, N, W, K) + tp * g_gen(1, N, W, K), DUAL[1]) > h,
                    "multiplier", "left of t")
        elif tp > t:
            require(divf(f_gen(2, N, W, K) + tp * g_gen(2, N, W, K), DUAL[2]) > h,
                    "multiplier", "right of t")
    h0 = combined_h(fr(0))
    require(h0 == H0_CLAIM, "multiplier", "H at t=0")
    note("H", h)
    note("slope1", slopes[0])
    note("slope2", slopes[1])
    print("multiplier ok: t = 19/68 unique global minimizer, H = 800/86411 tied at j = 1,2")


def variance_floor():
    for z in range(-40, 41):
        for kk in range(-40, 41):
            product = (z - kk) * (z - kk - 1)
            require(product >= 0, "variance_floor",
                    "pointwise z=%d k=%d" % (z, kk))
    for kk in range(0, 25):
        for r in (fr(0), fr(1, 3), fr(1, 2), fr(2, 3), fr(9, 10), fr(1, 7)):
            u = kk + r
            lhs = (2 * kk + 1) * u - kk * (kk + 1) - u * u
            require(lhs == r * (1 - r), "variance_floor",
                    "identity k=%d r=%s" % (kk, fstr(r)))
    for m in (1, 2, 65719, 65720, 65757, 66079):
        a = (MEAN_NUM * m) % CTEST
        b = (2 * MEAN_NUM * m) % CTEST
        require(fr(MEAN_NUM * m, CTEST) == fr((MEAN_NUM * m) // CTEST) + fr(a, CTEST),
                "variance_floor", "mean X m=%d" % m)
        require(fr(2 * MEAN_NUM * m, CTEST) == fr((2 * MEAN_NUM * m) // CTEST) + fr(b, CTEST),
                "variance_floor", "mean X+Y m=%d" % m)
    print("variance_floor ok: finite checks of the integer variance inequality and mean residues")


def exclusion():
    t = T
    h = combined_h(t)
    first = 0
    for m in range(1, LP_CAP + 1):
        if gap_value(m, t, h) > 0:
            first = m
            break
    require(first == FIRST_EXCL, "exclusion", "first excluded size")
    cnt = 0
    best = None
    best_m = 0
    for m in range(FIRST_EXCL, LP_CAP + 1):
        g = gap_value(m, t, h)
        require(g > 0, "exclusion", "size %d not excluded" % m)
        cnt += 1
        if best is None or g < best:
            best = g
            best_m = m
    require(cnt == RANGE_COUNT, "exclusion", "range count")
    require(best == DEF_CLAIM, "exclusion", "minimum positive gap")
    require(best_m == FIRST_EXCL, "exclusion", "minimum location")
    g72 = gap_value(FIRST_EXCL, t, h)
    require(g72 == DEF_CLAIM, "exclusion", "deficit at first excluded size")
    require(gcd(DEF_CLAIM.numerator, DEF_CLAIM.denominator) == 1, "exclusion",
            "deficit fully reduced")
    g71 = gap_value(FIRST_EXCL - 1, t, h)
    require(g71 <= 0, "exclusion", "boundary size passes")
    require(g71 == GAP65719_CLAIM, "exclusion", "boundary value")
    note("first_excluded", first)
    note("deficit", g72)
    note("gap_boundary", g71)
    print("exclusion ok: first excluded M = %d, deficit %s, all %d sizes in [%d, %d] excluded"
          % (first, DEF_TEXT, cnt, FIRST_EXCL, LP_CAP))


def prior_bound():
    t0 = fr(0)
    h0 = combined_h(t0)
    require(h0 == H0_CLAIM, "prior_bound", "H at t=0")
    first = 0
    for m in range(1, LP_CAP + 1):
        if gap_value(m, t0, h0) > 0:
            first = m
            break
    require(first == FIRST_EXCL0, "prior_bound", "first excluded size at t=0")
    cnt = 0
    for m in range(FIRST_EXCL0, LP_CAP + 1):
        require(gap_value(m, t0, h0) > 0, "prior_bound", "size %d not excluded" % m)
        cnt += 1
    require(cnt == RANGE_COUNT0, "prior_bound", "range count")
    g = gap_value(PRIOR, t0, h0)
    require(g <= 0, "prior_bound", "boundary size passes")
    require(g == GAP0_PRIOR_CLAIM, "prior_bound", "boundary value")
    require(PRIOR == FIRST_EXCL0 - 1, "prior_bound", "prior bound value")
    note("prior_first_excluded", first)
    print("prior_bound ok: t = 0 gives the single-set baseline %d" % PRIOR)


def ratio_pair(j, p, q):
    """(f_j + (p/q) g_j)/y_j as a reduced integer pair (num, den), den > 0"""
    fj = f_gen(j, N, W, K)
    gj = g_gen(j, N, W, K)
    yj = DUAL[j]
    num = (fj.numerator * q * gj.denominator + p * gj.numerator * fj.denominator) * yj.denominator
    den = fj.denominator * q * gj.denominator * yj.numerator
    g = gcd(num, den)
    return (num // g, den // g)


def nearby_scan():
    require(f_gen(K, N, W, K) > 0 and g_gen(K, N, W, K) >= 0 and DUAL[K] > 0,
            "nearby_scan", "H positive on [0,1] via j=K term")
    A2 = [0] * (LP_CAP + 1)
    B1 = [0] * (LP_CAP + 1)
    PP = [0] * (LP_CAP + 1)
    for m in range(1, LP_CAP + 1):
        a = (MEAN_NUM * m) % CTEST
        b = (2 * MEAN_NUM * m) % CTEST
        A2[m] = 2 * a * (CTEST - a)
        B1[m] = b * (CTEST - b)
        PP[m] = CTEST * m * (LP_CAP - m)

    def scan_bound(p, q):
        best = None
        for j in range(1, K + 1):
            r = ratio_pair(j, p, q)
            if best is None or r[0] * best[1] > best[0] * r[1]:
                best = r
        hn, hd = best
        require(hn > 0, "nearby_scan", "H positive at %d/%d" % (p, q))
        num = (2 * q - p) * CTEST * hd
        den = 8 * q * hn

        def cond(m):
            return m * (LP_CAP - m) * den < num

        lo, hi = 1, LP_CAP // 2
        if not cond(1):
            mlo = 0
        elif cond(hi):
            mlo = hi
        else:
            while lo < hi:
                mid = (lo + hi + 1) // 2
                if cond(mid):
                    lo = mid
                else:
                    hi = mid - 1
            mlo = lo
        lo, hi = LP_CAP // 2 + 1, LP_CAP
        if not cond(hi):
            mhi = LP_CAP + 1
        elif cond(lo):
            mhi = lo
        else:
            while lo < hi:
                mid = (lo + hi) // 2
                if cond(mid):
                    hi = mid
                else:
                    lo = mid + 1
            mhi = lo
        for m in range(1, mlo + 1):
            if hd * ((q - p) * A2[m] + p * B1[m]) > 2 * q * hn * PP[m]:
                return m - 1
        for m in range(mhi, LP_CAP + 1):
            if hd * ((q - p) * A2[m] + p * B1[m]) > 2 * q * hn * PP[m]:
                return m - 1
        return LP_CAP

    scanned = 0
    best = None
    ties = 0
    worst = None
    worst_pq = None
    samples = []
    bound_record = None
    bound_zero = None
    for q in range(1, SCAN_Q + 1):
        for p in range(0, q + 1):
            if gcd(p, q) != 1:
                continue
            scanned += 1
            if scanned % 149 == 0:
                samples.append((p, q))
            b = scan_bound(p, q)
            if (p, q) == (T.numerator, T.denominator):
                bound_record = b
            if (p, q) == (0, 1):
                bound_zero = b
            if best is None or b < best:
                best = b
                ties = 1
            elif b == best:
                ties += 1
            if worst is None or b > worst:
                worst = b
                worst_pq = (p, q)
    require(scanned == SCAN_COUNT, "nearby_scan", "scanned count")
    require(best == SCAN_BEST, "nearby_scan", "best bound in scan")
    require(ties == SCAN_TIES, "nearby_scan", "tie count at best bound")
    require(worst == SCAN_WORST, "nearby_scan", "worst bound in scan")
    require(fstr(fr(worst_pq[0], worst_pq[1])) == SCAN_WORST_T, "nearby_scan",
            "worst multiplier")
    require(bound_record == RECORD, "nearby_scan", "bound at t = 19/68")
    require(bound_zero == PRIOR, "nearby_scan", "bound at t = 0")
    for (p, q) in samples + [(T.numerator, T.denominator), (0, 1), (1, 1)]:
        t = fr(p, q)
        h = combined_h(t)
        hn, hd = h.numerator, h.denominator
        for m in (1, 2, 3, FIRST_EXCL - 1, FIRST_EXCL, FIRST_EXCL + 1, LP_CAP):
            g = gap_value(m, t, h)
            lhs = hd * ((q - p) * A2[m] + p * B1[m])
            rhs = 2 * q * hn * PP[m]
            sign_int = 1 if lhs > rhs else (-1 if lhs < rhs else 0)
            sign_frac = 1 if g > 0 else (-1 if g < 0 else 0)
            require(sign_int == sign_frac, "nearby_scan",
                    "cleared/Fraction agreement at %d/%d m=%d" % (p, q, m))
    note("scan", {"scanned": scanned, "best": best, "ties": ties, "worst": worst,
                  "worst_multiplier": SCAN_WORST_T})
    print("nearby_scan ok: %d multipliers with q <= %d, best bound %d (%d ties), worst %d at t = %s"
          % (scanned, SCAN_Q, best, ties, worst, SCAN_WORST_T))


def claims():
    require(RECORD == FIRST_EXCL - 1, "claims", "record value")
    require(LP_CAP == CITED + 1, "claims", "LP ceiling")
    require(PRIOR == FIRST_EXCL0 - 1, "claims", "prior bound value")
    require("A(%d,%d,%d) <= %d" % (N, DMIN, W, RECORD) == THEOREM_TEXT, "claims",
            "theorem statement")
    require(fstr(NOTES["deficit"]) == DEF_TEXT, "claims", "deficit text")
    require(fstr(NOTES["H"]) == H_TEXT, "claims", "H text")
    print("claims ok: theorem '%s', deficit %s, cited %d, baseline %d"
          % (THEOREM_TEXT, DEF_TEXT, CITED, PRIOR))


# ---------------------------------------------------------------------------
# certificate emission and entry point
# ---------------------------------------------------------------------------
def certificate_bytes(notes):
    """Serialize verified results to canonical UTF-8 bytes."""
    cert = {
        "theorem": THEOREM_TEXT,
        "record": RECORD,
        "parameters": {"n": N, "d": DMIN, "w": W, "min_johnson_distance": DELTA,
                       "test_set_size": K},
        "constants": {"C(27,8)": CTEST, "C(19,8)": LPAIR, "C(27,11)": WORDS,
                      "mean_numerator": MEAN_NUM},
        "distance_distribution": {"v_s": notes["v_s"]},
        "johnson_psd": {"kernel_square_identities": notes["kernel_square_identities"]},
        "dual_vector": {"y_j": notes["dual"], "sum": CITED, "lp_ceiling": LP_CAP,
                        "row_coefficients": notes["dual_coeffs"]},
        "expansion": {"f_j": notes["f_j"], "g_j": notes["g_j"], "P_s": notes["P_s"]},
        "multiplier": {"t": fstr(T), "H": fstr(notes["H"]), "tie_j": [1, 2],
                       "slope_j1": fstr(notes["slope1"]),
                       "slope_j2": fstr(notes["slope2"]),
                       "H_at_t0": fstr(H0_CLAIM), "unique_global_minimizer": True},
        "exclusion": {"first_excluded_size": notes["first_excluded"],
                      "deficit": fstr(notes["deficit"]),
                      "deficit_fully_reduced": True,
                      "gap_at_boundary": fstr(notes["gap_boundary"]),
                      "boundary_size": FIRST_EXCL - 1,
                      "sizes_checked": [FIRST_EXCL, LP_CAP],
                      "size_count": RANGE_COUNT,
                      "min_positive_gap": fstr(notes["deficit"]),
                      "min_positive_gap_at": FIRST_EXCL},
        "prior_bound": {"t": "0", "H": fstr(H0_CLAIM),
                        "first_excluded_size": notes["prior_first_excluded"],
                        "bound": PRIOR, "gap_at_boundary": fstr(GAP0_PRIOR_CLAIM),
                        "boundary_size": PRIOR, "size_count": RANGE_COUNT0},
        "nearby_scan": notes["scan"],
        "checks": list(CHECK_NAMES),
    }
    return (json.dumps(cert, indent=1, sort_keys=True) + "\n").encode("utf-8")


def verify():
    NOTES.clear()
    source_lint()
    target_parameters()
    johnson_basics()
    orthogonality()
    target_psd()
    eigenidentity_small()
    dual_feasibility()
    counting_small()
    expansion_identities()
    multiplier()
    variance_floor()
    exclusion()
    prior_bound()
    nearby_scan()
    claims()
    return certificate_bytes(NOTES)


def compare_certificate(blob):
    try:
        with open(os.path.join(HERE, CERTIFICATE), "rb") as handle:
            stored = handle.read()
    except OSError as err:
        raise VerificationError("certificate", "cannot read existing certificate") from err
    require(stored == blob, "certificate", "canonical bytes mismatch")


def main(argv):
    if len(argv) > 1:
        sys.stderr.write("usage: verify_a27_6_11.py\n")
        return 2
    try:
        blob = verify()
        compare_certificate(blob)
    except VerificationError as err:
        print("FAIL " + err.check + " " + err.msg)
        return SEMANTIC_FAILURE
    print("certificates: a27_6_11_certificates.json sha256 "
          + hashlib.sha256(blob).hexdigest())
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
