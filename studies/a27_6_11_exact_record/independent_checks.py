#!/usr/bin/env python3
'''Second exact check of A(27,6,11) <= 65719.

Uses integer pairs and reads neither the primary verifier nor its certificate.
It shares the problem parameters, target results and a choice of dual support.
It derives the eigenvalues by binomial inversion, solves for the dual and
primal coefficients, and recovers the moments by orthogonal projection.
The multiplier scan uses an affine endpoint argument and a Farey sequence.
'''
import hashlib
import itertools
import sys

STEP = ['boot']


def die(msg):
    print('INDEPENDENT-FAIL ' + STEP[0] + ' ' + msg)
    sys.exit(1)


def chk(cond, msg):
    if not cond:
        die(msg)


# ---- hand-rolled integer utilities (no library rationals, no math module) ----

def gcdn(a, b):
    a = abs(a)
    while b:
        a, b = b, a % b
    return a


def binom(n, r):
    if r < 0 or r > n:
        return 0
    r = min(r, n - r)
    top = 1
    bot = 1
    for i in range(r):
        top *= n - i
        bot *= i + 1
    return top // bot


def rnew(n, d):
    if d < 0:
        n, d = -n, -d
    g = gcdn(n, d)
    return (n // g, d // g)


def radd(x, y):
    return rnew(x[0] * y[1] + y[0] * x[1], x[1] * y[1])


def rsub(x, y):
    return rnew(x[0] * y[1] - y[0] * x[1], x[1] * y[1])


def rmul(x, y):
    return rnew(x[0] * y[0], x[1] * y[1])


def rcmp(x, y):
    lhs = x[0] * y[1]
    rhs = y[0] * x[1]
    return (lhs > rhs) - (lhs < rhs)


def rtext(x):
    if x[1] == 1:
        return str(x[0])
    return str(x[0]) + '/' + str(x[1])


# ---- scheme data, rebuilt from scratch ----

NN, WW, KK = 27, 11, 8
CC = binom(NN, KK)          # 2220075
LL = binom(NN - KK, KK)     # 75582
VV = binom(NN, WW)           # 13037895
MU = binom(WW, KK)           # 165
DISTANCE = 3
CAP = 66079
REC = 65719
BASELINE = 65756


def eig(s, j, n, w):
    # Invert the inclusion kernels C(|X intersect Y|, l) to get A_s.
    common = w - s
    value = 0
    for l in range(common, w + 1):
        inclusion = binom(w - j, l - j) * binom(n - l - j, w - l)
        term = binom(l, common) * inclusion
        value += -term if (l - common) % 2 else term
    return value


VS = [binom(WW, s) * binom(NN - WW, s) for s in range(WW + 1)]
EIG = [[eig(s, j, NN, WW) for j in range(WW + 1)] for s in range(WW + 1)]


def pcoef(s, w, k):
    # Inclusion-exclusion over points used by both test sets.
    count = 0
    for i in range(k + 1):
        term = binom(w - s, i) * binom(w - i, k - i) * binom(w - i, k - i)
        count += -term if i % 2 else term
    return count


def project_moments(n, w, k, eigenvalues):
    # Since E^T diag(1/v) E is diagonal, its weighted inverse applied to
    # v_s times each pair count cancels the valencies in the dot products.
    pairs = [pcoef(s, w, k) for s in range(w + 1)]
    single = [binom(w - s, k) for s in range(w + 1)]
    population = binom(n, w)
    partners = binom(n - k, k)
    same, disjoint = [], []
    for j in range(w + 1):
        dimension = binom(n, j) - binom(n, j - 1)
        same.append(rnew(dimension * sum(e[j] * a for e, a in zip(eigenvalues, single)),
                         population))
        disjoint.append(rnew(dimension * sum(e[j] * b for e, b in zip(eigenvalues, pairs)),
                             population * partners))
    return same, disjoint, pairs


def solve(matrix, rhs):
    rows = [list(row) + [target] for row, target in zip(matrix, rhs)]
    for col in range(len(rows)):
        pivot = next((i for i in range(col, len(rows)) if rows[i][col][0]), None)
        chk(pivot is not None, 'singular system')
        rows[col], rows[pivot] = rows[pivot], rows[col]
        num, den = rows[col][col]
        rows[col] = [rmul(v, (den, num)) for v in rows[col]]
        for i, row in enumerate(rows):
            if i != col and row[col][0]:
                rows[i] = [rsub(v, rmul(row[col], p)) for v, p in zip(row, rows[col])]
    return [row[-1] for row in rows]


def ratio_line(f, g, y):
    inverse = (y[1], y[0])
    return rmul(f, inverse), rmul(g, inverse)


def affine(line, t):
    intercept, slope = line
    return radd(intercept, rmul(slope, t))


def hmax(t, lines):
    best = affine(lines[0], t)
    for line in lines[1:]:
        value = affine(line, t)
        if rcmp(value, best) > 0:
            best = value
    return best


def gapair(m, t, h):
    # necessary-condition gap as an int pair; positive means size m is excluded
    p, q = t
    a = (MU * m) % CC
    b = (2 * MU * m) % CC
    flo = radd(rmul(rnew(q - p, q), (a * (CC - a), 1)),
               rmul(rnew(p, 2 * q), (b * (CC - b), 1)))
    rhs = rmul(h, (CC * m * (CAP - m), 1))
    return rsub(flo, rhs)


# ---- sections ----

def sec_eigen():
    STEP[0] = 'eigen'
    for s in range(WW + 1):
        chk(VS[s] == binom(WW, s) * binom(NN - WW, s), 'v_%d closed form' % s)
        chk(VS[s] == eig(s, 0, NN, WW), 'v_%d eigenvalue' % s)
    chk(sum(VS) == VV, 'word total')
    cnt = 0
    for j in range(WW + 1):
        for jp in range(WW + 1):
            acc = (0, 1)
            for s in range(WW + 1):
                acc = radd(acc, rnew(eig(s, j, NN, WW) * eig(s, jp, NN, WW), VS[s]))
            if j == jp:
                mult = binom(NN, j) - binom(NN, j - 1)
                chk(acc == rnew(VV, mult), 'orthogonality diagonal %d' % j)
                chk(rcmp(acc, (0, 1)) > 0, 'orthogonality positive %d' % j)
            else:
                chk(acc == (0, 1), 'orthogonality off-diagonal %d,%d' % (j, jp))
            cnt += 1
    chk(cnt == 144, 'orthogonality count')
    print('eigen ok: inclusion inversion and %d orthogonality identities' % cnt)


def sec_psd():
    STEP[0] = 'PSD'
    denominator = 1
    for size in VS:
        denominator = denominator * size // gcdn(denominator, size)
    kernels = [[EIG[s][j] * (denominator // VS[s]) for s in range(WW + 1)]
               for j in range(WW + 1)]
    for s in range(WW + 1):
        squares = [0] * (WW + 1)
        total = 0
        for a in range(WW + 1):
            for b in range(WW + 1):
                # Fix both distances first and sum over the triple overlap.
                multiplicity = sum(
                    binom(WW - s, u) * binom(s, WW - a - u) * binom(s, WW - b - u)
                    * binom(NN - WW - s, a + b + u - WW)
                    for u in range(WW - s + 1)
                )
                total += multiplicity
                for j, k in enumerate(kernels):
                    squares[j] += multiplicity * k[a] * k[b]
        chk(total == VV, 'intersection sum at distance %d' % s)
        for j, k in enumerate(kernels):
            dimension = binom(NN, j) - binom(NN, j - 1)
            chk(dimension > 0, 'positive kernel scale')
            chk(dimension * squares[j] == VV * denominator * k[s],
                'cleared kernel square j=%d s=%d' % (j, s))
    print('PSD ok: 144 cleared kernel-square identities with positive scales')


def sec_hidentity():
    STEP[0] = 'hidentity'
    total = 0
    for (n, w) in ((6, 2), (8, 3), (9, 5), (10, 4)):
        words = [sum(1 << b for b in c) for c in itertools.combinations(range(n), w)]
        jmax = min(w, n - w)
        for j in range(1, jmax + 1):
            prs = [(i, j + i) for i in range(j)]

            def hv(y):
                r = 1
                for (a, b) in prs:
                    r = r * (((y >> a) & 1) - ((y >> b) & 1))
                return r

            x0 = sum(1 << b for b in tuple(range(j)) + tuple(range(2 * j, w + j)))
            hx = hv(x0)
            chk(x0 in words and hx == 1, 'nonzero h evaluation')
            for s in range(jmax + 1):
                acc = 0
                for y in words:
                    if bin(x0 & ~y).count('1') == s:
                        acc += hv(y)
                chk(acc == eig(s, j, n, w) * hx, 'h identity n=%d w=%d j=%d s=%d' % (n, w, j, s))
                total += 1
    print('hidentity ok: %d brute-forced identities with nonzero h' % total)


def sec_dual():
    STEP[0] = 'dual and primal'
    distances = range(DISTANCE, WW + 1)
    # Choose the nine-column support, then derive every nonzero coefficient.
    support = tuple(range(1, KK + 1)) + (WW,)
    dual = [(0, 1)] * (WW + 1)
    for j, y in zip(support, solve([[(EIG[s][j], 1) for j in support] for s in distances],
                                   [(-VS[s], 1) for s in distances])):
        chk(y[0] > 0, 'positive dual coefficient j=%d' % j)
        dual[j] = y
    for s in distances:
        chk(sum_rationals(rmul(y, (e, 1)) for y, e in zip(dual, EIG[s])) == (-VS[s], 1),
            'dual row s=%d' % s)
    chk(sum_rationals(dual) == (CAP - 1, 1), 'dual objective')

    # Complementary slackness suggests D_j=0 for j in the recovered support.
    # Check feasibility of that primal solution against every transform row.
    primal = solve([[rnew(EIG[s][j], VS[s]) for s in distances] for j in support],
                   [(-1, 1)] * len(support))
    chk(all(value[0] >= 0 for value in primal), 'primal nonnegativity')
    transform = [radd((1, 1), sum_rationals(
        rmul(value, rnew(EIG[s][j], VS[s])) for s, value in zip(distances, primal)
    )) for j in range(WW + 1)]
    chk(all(value[0] >= 0 for value in transform), 'primal transform nonnegativity')
    chk(all(transform[j] == (0, 1) for j in support), 'primal complementary slackness')
    chk(transform[0] == (CAP, 1), 'matching objectives')
    print('dual and primal ok: recovered feasible witnesses, exact LP optimum %d' % CAP)
    return dual


def sum_rationals(terms):
    total = (0, 1)
    for term in terms:
        total = radd(total, term)
    return total


def sec_counting():
    STEP[0] = 'counting'
    for (n, w, k) in ((7, 3, 2), (8, 3, 2), (9, 4, 2), (10, 4, 3), (11, 4, 2)):
        words = [frozenset(c) for c in itertools.combinations(range(n), w)]
        tests = [frozenset(c) for c in itertools.combinations(range(n), k)]
        nt = len(tests)
        lp = binom(n - k, k)
        vs = [eig(s, 0, n, w) for s in range(w + 1)]
        chk(all(v > 0 for v in vs), 'positive v_s at %d,%d' % (n, w))
        eigenvalues = [[eig(s, j, n, w) for j in range(w + 1)] for s in range(w + 1)]
        fs, gs, pairs = project_moments(n, w, k, eigenvalues)
        for s in range(w + 1):
            lhs = (0, 1)
            for j in range(k + 1):
                lhs = radd(lhs, rmul(fs[j], (eig(s, j, n, w), 1)))
            chk(lhs == rnew(vs[s] * binom(w - s, k), 1), 'f ident %d,%d,%d,%d' % (n, w, k, s))
            lhs2 = (0, 1)
            for j in range(k + 1):
                lhs2 = radd(lhs2, rmul(gs[j], (eig(s, j, n, w), 1)))
            chk(rmul(lhs2, (lp, 1)) == rnew(vs[s] * pairs[s], 1),
                'g ident %d,%d,%d,%d' % (n, w, k, s))
        x0 = words[0]
        rest = [b for b in range(n) if b not in x0]
        for s in range(w + 1):
            if s > len(rest):
                continue
            y0 = frozenset(sorted(x0)[:w - s] + rest[:s])
            chk(len(x0 - y0) == s, 'pair distance')
            cnt = 0
            for S in tests:
                if not S <= x0:
                    continue
                for T in tests:
                    if T <= y0 and not (S & T):
                        cnt += 1
            chk(cnt == pairs[s], 'P enum %d,%d,%d,%d' % (s, n, w, k))
        for trial in range(2):
            step = 4 + trial
            code = [x for i, x in enumerate(words) if i % step != 1]
            chk(1 < len(code) < len(words), 'code size')
            m = len(code)
            B = [0] * (w + 1)
            for x in code:
                for y in code:
                    B[len(x - y)] += 1
            D = []
            for j in range(w + 1):
                d = (0, 1)
                for s in range(w + 1):
                    d = radd(d, rnew(eig(s, j, n, w) * B[s], m * vs[s]))
                D.append(d)
            contain = [sum(1 for x in code if S <= x) for S in tests]
            ex2 = (0, 1)
            for c in contain:
                ex2 = radd(ex2, rnew(c * c, nt))
            fexp = (0, 1)
            for j in range(k + 1):
                fexp = radd(fexp, rmul(fs[j], D[j]))
            chk(ex2 == rmul(fexp, rnew(m, nt)), 'EX2 %d,%d,%d,%d' % (n, w, k, trial))
            exy = (0, 1)
            np = 0
            for i1 in range(nt):
                for i2 in range(nt):
                    if tests[i1].isdisjoint(tests[i2]):
                        exy = radd(exy, (contain[i1] * contain[i2], 1))
                        np += 1
            chk(np == nt * lp, 'disjoint pairs')
            gexp = (0, 1)
            for j in range(k + 1):
                gexp = radd(gexp, rmul(gs[j], D[j]))
            chk(rmul(exy, rnew(1, nt * lp)) == rmul(gexp, rnew(m, nt)),
                'EXY %d,%d,%d,%d' % (n, w, k, trial))
    print('counting ok: moment expansions brute-forced on 5 small schemes x 2 codes')


def sec_target(dual):
    STEP[0] = 'target'
    fs, gs, pairs = project_moments(NN, WW, KK, EIG)
    chk(fs[0] == gs[0] == rnew(MU * MU, CC), 'centering coefficients')
    chk(all(f == g == (0, 1) for f, g in zip(fs[KK + 1:], gs[KK + 1:])),
        'moments supported through test-set size')
    for s, eigenvalues in enumerate(EIG):
        single = sum_rationals(rmul(f, (e, 1)) for f, e in zip(fs, eigenvalues))
        pair = sum_rationals(rmul(g, (e, 1)) for g, e in zip(gs, eigenvalues))
        chk(single == (VS[s] * binom(WW - s, KK), 1), 'single moment s=%d' % s)
        chk(rmul(pair, (LL, 1)) == (VS[s] * pairs[s], 1), 'paired moment s=%d' % s)

    lines = [ratio_line(fs[j], gs[j], dual[j]) for j in range(1, KK + 1)]
    (a, slope1), (b, slope2) = lines[:2]
    rise = rsub(slope2, slope1)
    chk(rcmp(slope1, (0, 1)) < 0 < rcmp(slope2, (0, 1)), 'opposite slopes')
    t = rmul(rsub(a, b), (rise[1], rise[0]))
    h = affine(lines[0], t)
    chk(t == (19, 68) and h == (800, 86411), 'crossing and height')
    chk(affine(lines[1], t) == h, 'equal at crossing')
    chk(all(rcmp(affine(line, t), h) < 0 for line in lines[2:]), 'strictly below crossing')
    chk(slope1 == (-1280, 289731) and slope2 == (140, 96577), 'exact slopes')
    print('target ok: 24 moment identities by inversion, crossing at %s with H=%s'
          % (rtext(t), rtext(h)))
    return t, lines


def sec_floor():
    STEP[0] = 'floor'
    for z in range(-50, 51):
        for k in range(-50, 51):
            chk((z - k) * (z - k - 1) >= 0, 'pointwise %d %d' % (z, k))
    for k in range(0, 30):
        for r in ((0, 1), (1, 3), (1, 2), (2, 3), (9, 10), (1, 7), (5, 6)):
            u = radd((k, 1), r)
            lhs = rsub(rsub(rmul((2 * k + 1, 1), u), (k * (k + 1), 1)), rmul(u, u))
            chk(lhs == rmul(r, rsub((1, 1), r)), 'floor identity %d %s' % (k, rtext(r)))
    print('floor ok: finite samples of the consecutive-integer product and remainder identity')


def sec_exclusion(t, lines):
    STEP[0] = 'exclusion'
    h = hmax(t, lines)
    # full scan for the first excluded size, pair arithmetic
    first = 0
    for m in range(1, CAP + 1):
        if rcmp(gapair(m, t, h), (0, 1)) > 0:
            first = m
            break
    chk(first == 65720, 'first excluded size')
    # every size in [65720, 66079] excluded, pair arithmetic
    cnt = 0
    for m in range(65720, CAP + 1):
        chk(rcmp(gapair(m, t, h), (0, 1)) > 0, 'size %d not excluded' % m)
        cnt += 1
    chk(cnt == 360, 'range count')
    chk(rcmp(gapair(65719, t, h), (0, 1)) <= 0, 'boundary 65719')
    chk(gapair(65719, t, h) == (-180924915600, 289), 'boundary value')
    # the decisive cleared-denominator statement at M = 65720, pure ints
    m = 65720
    a = (MU * m) % CC
    b = (2 * MU * m) % CC
    p, q = t
    flo = rnew(2 * (q - p) * a * (CC - a) + p * b * (CC - b), 2 * q)
    rhs = rmul(h, (CC * m * (CAP - m), 1))
    chk((1156 * flo[0]) % flo[1] == 0, '1156 clears floor side')
    chk((1156 * rhs[0]) % rhs[1] == 0, '1156 clears bound side')
    fl = 1156 * flo[0] // flo[1]
    rh = 1156 * rhs[0] // rhs[1]
    chk(fl - rh == 531063658125, 'cleared deficit')
    chk(fl > rh, 'necessary condition violated at 65720')
    chk(gcdn(531063658125, 1156) == 1, 'deficit fully reduced')
    # second clearing by the full denominator 691288 = lcm(68, 136, 86411)
    chk(691288 % 68 == 0 and 691288 % 136 == 0 and 691288 % 86411 == 0, 'lcd')
    fl2 = 691288 * flo[0] // flo[1] if (691288 * flo[0]) % flo[1] == 0 else None
    rh2 = 691288 * rhs[0] // rhs[1] if (691288 * rhs[0]) % rhs[1] == 0 else None
    chk(fl2 is not None and rh2 is not None, '691288 clears both sides')
    chk(fl2 - rh2 == 598 * 531063658125, 'lcd deficit')
    # Compute the single-set baseline.
    h0 = hmax((0, 1), lines)
    chk(h0 == (160, 15249), 'H0')
    first0 = 0
    for m in range(1, CAP + 1):
        if rcmp(gapair(m, (0, 1), h0), (0, 1)) > 0:
            first0 = m
            break
    chk(first0 == 65757, 'first excluded at t=0')
    cnt0 = 0
    for m in range(65757, CAP + 1):
        chk(rcmp(gapair(m, (0, 1), h0), (0, 1)) > 0, 't0 size %d' % m)
        cnt0 += 1
    chk(cnt0 == 323, 't0 range count')
    chk(gapair(65756, (0, 1), h0) == (-1137549600, 1), 't0 boundary value')
    chk(rcmp(gapair(65756, (0, 1), h0), (0, 1)) <= 0, 't0 boundary')
    print('exclusion ok: 1156-cleared deficit 531063658125 at M = 65720, '
          'all 360 sizes excluded, t = 0 gives %d' % BASELINE)


def farey(order):
    # Adjacent fractions begin at 0/1 and 1/order.
    a, b, c, d = 0, 1, 1, order
    yield a, b
    while c <= d:
        yield c, d
        k = (order + b) // d
        a, b, c, d = c, d, k * c - a, k * d - b


def sec_scan(t, lines):
    STEP[0] = 'scan'
    zero, one = (0, 1), (1, 1)
    intervals = ((zero, t, lines[0]), (t, one, lines[1]))
    for left, right, active in intervals:
        for endpoint in (left, right):
            chk(affine(active, endpoint) == hmax(endpoint, lines), 'envelope at endpoint')

    # Endpoint dominance proves the envelope is affine on each interval.
    # Each fixed-size gap is also affine there. Check the three endpoints
    # to rule out any violation below the boundary for every real t in [0,1].
    endpoints = [(value, hmax(value, lines)) for value in (zero, t, one)]
    for m in range(1, REC + 1):
        chk(all(gapair(m, x, h)[0] <= 0 for x, h in endpoints), 'global boundary m=%d' % m)

    size_terms = []
    for m in range(REC + 1, CAP + 1):
        a, b = MU * m % CC, 2 * MU * m % CC
        at_zero = 2 * a * (CC - a)
        size_terms.append((at_zero, b * (CC - b) - at_zero, 2 * CC * m * (CAP - m)))

    bounds = {}
    for p, q in farey(160):
        active = lines[0] if p * t[1] <= q * t[0] else lines[1]
        hn, hd = affine(active, (p, q))
        bounds[p, q] = next(
            (bound for bound, (base, slope, rhs) in enumerate(size_terms, REC)
             if hd * (q * base + p * slope) > q * hn * rhs),
            CAP,
        )
    chk(len(bounds) == 7807, 'Farey cardinality')
    best, worst = min(bounds.values()), max(bounds.values())
    ties = sum(bound == best for bound in bounds.values())
    chk((best, ties, worst) == (REC, 48, 65798), 'scan extrema and ties')
    chk(bounds[one] == worst and bounds[zero] == BASELINE, 'endpoint bounds')
    chk(bounds[t] == REC and bounds[5, 18] == REC, 'crossing and nearby bounds')
    print('scan ok: %d fractions, best %d (%d ties), worst %d at t=1, '
          'no real t in [0,1] improves %d' % (len(bounds), best, ties, worst, REC))


def run(argv):
    if len(argv) > 1:
        sys.stderr.write('usage: independent_checks.py\n')
        return 2
    sec_eigen()
    sec_psd()
    sec_hidentity()
    dual = sec_dual()
    sec_counting()
    t, lines = sec_target(dual)
    sec_floor()
    sec_exclusion(t, lines)
    sec_scan(t, lines)
    summary = 'A(27,6,11) <= %d, deficit 531063658125/1156 at 65720' % REC
    print('INDEPENDENT-PASS ' + summary + ' sha256 ' + hashlib.sha256(summary.encode()).hexdigest())
    return 0


if __name__ == '__main__':
    sys.exit(run(sys.argv))
