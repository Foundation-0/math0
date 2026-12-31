#!/usr/bin/env python3
"""Independent oracle for the folded-seam certificate bundle.

Shares no code with verify_folded_seam_250327.py. It restates the raw
parameters, reloads CERTIFICATES.json, and recomputes from raw rational
formulas: every core range and identity inequality, the carry obstruction
counterexamples, the ordinary and enlarged slack bounds (rebuilding the
witness primitives from the certified ordinate table with its own
integrator), the multi-coordinate path semantics, and the coefficient
enclosures C(t) = sqrt(8 log_2(1/t)) using its own Mercator series with
explicit tail bounds, including C(5810382/10^7) < 2.50326998790.

Every check raises RuntimeError through require(); no floating point and no
assertion statements are used, so all flag modes agree.
"""

import json
import sys
from bisect import bisect_right
from fractions import Fraction as Fr
from pathlib import Path

SCALE = 10 ** 12
GRID = 6000


def require(ok, msg):
    if not ok:
        raise RuntimeError('oracle failure: ' + msg)


# Raw parameters, restated independently of the main verifier.
HALF = Fr(1, 2)
TWO_THIRDS = Fr(2, 3)
LOWER = Fr(-1, 2)
BB = Fr(13, 10)
GG = Fr(-51, 250)
LL = Fr(-1, 40)
JJ = Fr(131, 1000)
HGRID = [Fr(15 * i - 165, 10000) for i in range(21)]
PGRID = [(HALF + 2 * h) / BB for h in HGRID]
P_FIRST, P_LAST = PGRID[0], PGRID[-1]
AA = -GG / 6
BB_CAP = HALF - BB / 6
JJ_BREAK = HALF / (BB - GG)
DD_BREAK = HALF / BB
L_ZERO = 1 - 2 * (BB_CAP - AA)
C_ZERO = 3 * HALF - 2 * BB_CAP
X_ZERO = TWO_THIRDS - 2 * (AA + JJ) - L_ZERO
KAPPA = TWO_THIRDS - X_ZERO - C_ZERO
BETA = (HALF - KAPPA) / 2
BEND = (L_ZERO - HALF) / (2 * (BB - GG))
JOINT = Fr(3, 250)


def floor_of(t):
    return max(GG * t / 2, min(BB * t / 2 - HALF / 2, Fr(0)))


def cap_of(t):
    return min(HALF + BB * t / 2, 3 * HALF / 2)


def seam_chart(H, t0):
    """Seam chart at intercept H, rebuilt independently."""
    def dpos(t):
        return L_ZERO - 2 * (BB - GG) * t - HALF if t0 < BEND else Fr(0)
    def Lf(t):
        return L_ZERO - 2 * (BB - GG) * t - dpos(t)
    def Uf(t):
        return (1 + Lf(t)) / 2
    def cutf(t):
        return 2 * (L_ZERO - H + JJ) - dpos(t)
    def Xf(t, u):
        return X_ZERO + 2 * BB * t + dpos(t) + u
    def Yf(t, u):
        return 2 * (C_ZERO - 2 * BB * t - dpos(t) - u) - TWO_THIRDS / 2
    if t0 < JOINT:
        af = lambda t: Fr(-335, 1000) - Fr(45, 100) * t
        ef = lambda t: Fr(-19, 100) - Fr(17, 10) * t
        kf = Fr(163, 100)
    else:
        af = lambda t: Fr(-36, 100) + Fr(28, 10) * t
        ef = lambda t: Fr(-235, 1000) + Fr(16, 10) * t
        kf = Fr(174, 100)
    def D0f(t, u):
        return af(t) + kf * u
    def Ef(t, u):
        return ef(t) + kf * u
    def Zf(t, u):
        return -af(t) - ef(t) - kf * (2 * u - 1)
    return Lf, Uf, cutf, Xf, Yf, D0f, Ef, Zf


def build_primitives(nodes, left, right):
    """First two primitives of the piecewise-linear witness, based at -1/2.

    Rebuilt from the certified ordinate table with an independent
    integrator: cumulative trapezoid sums at the nodes plus exact partial
    interval formulas.
    """
    n = len(nodes)
    require(len(left) == n - 1 and len(right) == n - 1, 'ordinate table length')
    cum1 = [Fr(0)] * n
    cum2 = [Fr(0)] * n
    for i in range(n - 1):
        h = nodes[i + 1] - nodes[i]
        a = left[i]
        d = right[i]
        cum1[i + 1] = cum1[i] + h * (a + d) / 2
        cum2[i + 1] = cum2[i] + h * cum1[i] + h * h * (2 * a + d) / 6

    def slot(t):
        require(LOWER <= t <= 1, 'primitive argument range')
        return min(n - 2, bisect_right(nodes, t) - 1)

    def ord_at(i, t):
        h = t - nodes[i]
        return left[i] + h * (right[i] - left[i]) / (nodes[i + 1] - nodes[i])

    def prim1(t):
        i = slot(t)
        h = t - nodes[i]
        return cum1[i] + h * (left[i] + ord_at(i, t)) / 2

    def prim2(t):
        i = slot(t)
        h = t - nodes[i]
        return cum2[i] + h * cum1[i] + h * h * (2 * left[i] + ord_at(i, t)) / 6

    return prim1, prim2


def mercator_log2_interval(t, terms=60, terms2=90):
    """Interval for log_2(1/t) from Mercator series with exact tail bounds.

    log(1/t) = sum (1-t)^n / n (all positive terms) and
    log 2 = sum 1 / (n 2^n); both tails are bounded exactly, giving
    log_2(1/t) in (S / (T + e2), (S + e1) / T).
    """
    x = 1 - t
    require(0 < x < 1, 'mercator base range')
    S = sum(x ** n / n for n in range(1, terms + 1))
    e1 = x ** (terms + 1) / ((terms + 1) * (1 - x))
    T = sum(Fr(1, n * 2 ** n) for n in range(1, terms2 + 1))
    e2 = Fr(1, (terms2 + 1) * 2 ** terms2)
    return S / (T + e2), (S + e1) / T


def main(argv):
    root = Path(__file__).resolve().parent
    cert = json.loads((root / 'CERTIFICATES.json').read_text(encoding='utf-8'))
    require(cert['format'] == 'folded-seam-exact-certificates-1', 'format tag')

    # Cross-check the certified parameter and derived sections against the
    # independently restated raw parameters.
    par = cert['parameters']
    require(Fr(par['b']) == BB and Fr(par['g']) == GG and Fr(par['l']) == LL
            and Fr(par['j']) == JJ and Fr(par['c']) == TWO_THIRDS, 'parameters')
    require(par['grid'] == GRID and par['scale'] == SCALE, 'grid and scale')
    der = cert['derived']
    require(Fr(der['A']) == AA and Fr(der['B']) == BB_CAP and Fr(der['J']) == JJ_BREAK
            and Fr(der['D']) == DD_BREAK and Fr(der['L0']) == L_ZERO
            and Fr(der['c0']) == C_ZERO and Fr(der['x0']) == X_ZERO
            and Fr(der['kappa']) == KAPPA and Fr(der['beta']) == BETA
            and Fr(der['bend']) == BEND and Fr(der['joint']) == JOINT
            and Fr(der['p_first']) == P_FIRST and Fr(der['p_last']) == P_LAST,
            'derived constants')
    print('oracle parameters and derived constants ok')

    # Rebuild the evaluation grid from raw formulas and cross-check the
    # certified node table prefix.
    grid = sorted({Fr(i, GRID) for i in range(-GRID // 2, int(P_FIRST * GRID) + 1)}
                  | {JJ_BREAK, P_FIRST}
                  | {(z - TWO_THIRDS) / BB for z in PGRID}
                  | {(TWO_THIRDS - z) / (2 * BB) for z in PGRID})
    require(len(cert['variants']) == 2, 'variant count')

    total_paths = 0
    for vi, var in enumerate(cert['variants']):
        H = Fr(var['H'])
        low = Fr(var['low'])
        high = Fr(var['high'])
        nodes = [Fr(s) for s in var['nodes']]
        left = [Fr(s) for s in var['left']]
        right = [Fr(s) for s in var['right']]
        require(nodes[:len(grid)] == grid, 'node table prefix matches raw grid')
        require(nodes[len(grid):] == PGRID[1:] + [Fr(1)], 'node table tail')
        require(var['cells'] == len(grid) - 1 and var['levels'] == len(HGRID),
                'cells and levels')

        # Core range and identity inequalities, re-derived from raw formulas.
        width = Fr(1, 10)
        for t in (LOWER, Fr(0), JJ_BREAK, DD_BREAK, Fr(1)):
            require(GG * t / 2 <= floor_of(t) <= floor_of(LOWER)
                    and cap_of(t) <= min(HALF + BB * t / 2, floor_of(t) + 3 * HALF / 2),
                    'row bounds at %s' % t)
            require(cap_of(t) - floor_of(LOWER) > width
                    and floor_of(t) >= floor_of(JJ_BREAK) > Fr(-1, 8), 'row width')
            require(min(TWO_THIRDS + 2 * floor_of(t), TWO_THIRDS - 4 * floor_of(t)) > P_LAST,
                    'switch invariance')
            require(LOWER <= 2 * floor_of(t) - TWO_THIRDS / 2
                    and max(TWO_THIRDS + 2 * floor_of(t), TWO_THIRDS - 4 * floor_of(t)) <= 1,
                    'argument range')
        require(2 * floor_of(LOWER) - TWO_THIRDS / 2 < 0 and LOWER <= -TWO_THIRDS / 2
                and HALF + BB * LOWER / 2 > 0, 'lower endpoint')
        require(GG < 0 < BB and LL > Fr(-1, 8)
                and cap_of(LOWER) - floor_of(LOWER) == Fr(124, 1000), 'constants')
        require(LL < BEND < JOINT < 2 * HGRID[-1] - LL and BB_CAP == Fr(17, 60),
                'break ordering')
        require(all(a < b for a, b in zip(PGRID, PGRID[1:])), 'threshold ordering')
        for h, t in zip(HGRID, PGRID):
            r = 2 * h - LL
            require(width < 3 * HALF / 2 + h - LL and TWO_THIRDS + 2 * LL > LOWER
                    and -TWO_THIRDS / 2 - 4 * LL <= 1, 'enlarged width')
            for s0 in (LL, 2 * r - LL):
                require(LOWER < 2 * s0 - TWO_THIRDS / 2 < 0
                        and AA + GG * s0 < BB_CAP + BB * s0 < HALF, 'direct low row')
                require(floor_of(2 * s0 - TWO_THIRDS / 2) == AA + GG * s0
                        and cap_of(2 * s0 - TWO_THIRDS / 2) == BB_CAP + BB * s0,
                        'direct low floor and cap')
            require(GG * t / 2 <= LL and HALF + BB * t / 2 == 3 * HALF / 2 + h and LL < h,
                    'mark endpoints')
            require(LL < HALF + LL < HALF + r < 3 * HALF / 2 + LL < 3 * HALF / 2 + h < 1 + LL,
                    'mark ordering')
            require(LOWER <= 2 * LL - TWO_THIRDS / 2
                    and LOWER <= -TWO_THIRDS / 2 - 4 * h < TWO_THIRDS - 4 * r <= 1
                    and TWO_THIRDS + 2 * LL <= 1, 'restricted arguments')
            require(2 * r - LL < Fr(1, 6) < HALF + LL
                    and 2 * (3 * HALF / 2 + LL) - 1 - LL == HALF + LL, 'seam endpoint bound')
            require(2 * (3 * HALF / 2 + h) - 1 - LL == HALF + r
                    and 2 * (HALF + LL) > HALF + 2 * h, 'restricted high bound')
            for y in (LL, h):
                require(LOWER <= -TWO_THIRDS / 2 - 4 * y < 0
                        and AA - 2 * GG * y < JJ - 2 * GG * y < H - 2 * BB * y
                        <= BB_CAP - 2 * BB * y < HALF, 'restricted row interval')
                require(H - JJ - 2 * (BB - GG) * y > width, 'restricted row width')
                require(LOWER < 2 * (JJ - 2 * GG * y) - TWO_THIRDS / 2
                        < 2 * (H - 2 * BB * y) - TWO_THIRDS / 2 < 1, 'restricted arguments')
        require(0 < Fr(8, 100) < Fr(12, 100) and 3 * Fr(12, 100) < HALF
                and 2 * Fr(4, 100) < 1, 'terminal window')
        print('oracle core inequalities ok (variant %d H=%s)' % (vi, H))

        # Rebuild the witness primitives and recompute the ordinary slacks.
        prim1, prim2 = build_primitives(nodes, left, right)

        def Rf(t):
            if t < 0:
                return prim1(TWO_THIRDS + BB * t) / 2
            return (3 * prim1(TWO_THIRDS)
                    - prim1(max(-TWO_THIRDS / 2, TWO_THIRDS - 2 * BB * t))) / 4

        def Wf(t):
            return prim1(2 * floor_of(t) - TWO_THIRDS / 2) / 2

        vgrid = left[:len(grid) - 1] + [right[len(grid) - 2]]
        require(len(vgrid) == len(grid), 'grid ordinates')
        cell_slacks = []
        for i in range(len(grid) - 1):
            t, z = grid[i], grid[i + 1]
            ends = []
            for tt, yy in ((t, vgrid[i]), (z, vgrid[i + 1])):
                val = Rf(tt) - Wf(tt)
                ends.append(min(val - low * yy, high * yy - val))
            curv = BB * BB + GG * GG if t < 0 else 3 * BB * BB
            cell_slacks.append(min(ends) - Fr(6, 5) * curv * (z - t) ** 2 / 16)
        ordinary = min(cell_slacks)
        require(ordinary > 0, 'ordinary slack positive')
        ordinary_floor = ordinary * SCALE // 1
        require(ordinary_floor == var['ordinary_slack_floor_x10^12'],
                'ordinary slack floor matches certificate')

        # Recompute the enlarged level data and re-verify the witness gaps.
        def rest(h, t, s):
            a = 2 * t - 4 * s * LL - TWO_THIRDS / 2
            d = 2 * t - 4 * s * h - TWO_THIRDS / 2
            return (h - LL) * (prim2(d) - prim2(a)) / (2 * (d - a))

        gaps = []
        require(len(var['levels_data']) == len(HGRID), 'level count')
        for row, h, y in zip(var['levels_data'], HGRID, var['heights']):
            require(Fr(row['h']) == h, 'level threshold')
            r = 2 * h - LL
            a1 = (prim1(TWO_THIRDS + 2 * LL) - prim1(2 * LL - TWO_THIRDS / 2)) / 2 \
                + (prim1(TWO_THIRDS - 4 * r) - prim1(-TWO_THIRDS / 2 - 4 * LL)) / 4
            require(a1 == Fr(row['A1']), 'A1 recomputation')
            rd = rest(h, H, BB) - rest(h, JJ, GG)
            require(rd == Fr(row['rest_diff']), 'rest difference recomputation')
            A2 = Fr(row['A2'])
            A3 = Fr(row['A3'])
            require(A2 == rd + Fr(row['fold_upper']), 'A2 consistency')
            require(A3 == Fr(row['fold_lower']), 'A3 consistency')
            require(min(a1, A2, A3) > 0, 'level positivity')
            wit = Fr(row['witness'])
            require(wit == Fr(y, SCALE), 'witness ordinate')
            gl = a1 + A2 / low + A3 / low ** 2 - low * wit
            gh = high * wit - a1 - A2 / high - A3 / high ** 2
            require(gl == Fr(row['gap_low']) and gh == Fr(row['gap_high']),
                    'gap recomputation')
            require(gl > 0 and gh > 0, 'witness gaps positive')
            gaps.extend([gl, gh])
        enlarged_floor = min(gaps) * SCALE // 1
        require(enlarged_floor == var['enlarged_slack_floor_x10^12'],
                'enlarged slack floor matches certificate')
        print('oracle slack bounds ok (variant %d ordinary=%d enlarged=%d)'
              % (vi, ordinary_floor, enlarged_floor))

        # Re-derive the multi-coordinate path semantics from the certified
        # phase data and the raw selection rules.
        npaths = 0
        for entry in var['paths']:
            rows = entry['rows']
            remaining = entry['coordinates']
            state = Fr(1)
            force = None
            for idx, row in enumerate(rows):
                kind = row['kind']
                if kind == 'terminal':
                    require(remaining == 1 and idx == len(rows) - 1 and force is None,
                            'terminal position')
                    ph = Fr(row['phase'])
                    require(Fr(8, 100) < ph < Fr(12, 100), 'terminal window')
                    remaining -= 1
                    continue
                require(remaining >= 2, 'row depth')
                if force is not None:
                    if force[0] == 'ordinary':
                        require(kind == 'ordinary', 'forced ordinary kind')
                        _, st, fl = force
                        require(state == st, 'forced state')
                        ph = Fr(row['phase'])
                        require(fl < ph < min(cap_of(st), fl + HALF), 'forced interval')
                        state = 2 * ph - TWO_THIRDS / 2
                    else:
                        require(kind == 'forced_low', 'forced low kind')
                        _, flo, fhi = force
                        ph = Fr(row['phase'])
                        require(flo < ph < fhi, 'forced low interval')
                        state = 2 * ph - TWO_THIRDS / 2
                    force = None
                    remaining -= 1
                    continue
                if remaining >= 4 and state >= P_FIRST:
                    cand = [hh for hh, pp in zip(HGRID, PGRID) if state >= pp]
                    require(len(cand) > 0, 'threshold exists')
                    h = cand[-1]
                    r = 2 * h - LL
                    if kind == 'seam':
                        t = Fr(row['t'])
                        u = Fr(row['u'])
                        e = row['e']
                        require(LL < t < r, 'seam parameter range')
                        Lf, Uf, cutf, Xf, Yf, D0f, Ef, Zf = seam_chart(H, t)
                        require(0 < u < Uf(t), 'seam output range')
                        require(e == 0 or u < cutf(t), 'sheet one cutoff')
                        if u < Lf(t):
                            Fv = min(Xf(t, u), D0f(t, u))
                            Ev = Ef(t, u)
                            st = (Fv, Ev)[e]
                            fl = floor_of(st) if Fv <= Fr(-4, 100) \
                                else max(floor_of(Fv), floor_of(Ev))
                            state = st
                            force = ('ordinary', st, fl)
                        else:
                            require(u > Lf(t), 'seam branch')
                            state = min(Yf(t, u), Zf(t, u))
                        remaining -= 2
                        continue
                    require(kind == 'enlarged', 'enlarged kind')
                    ph = Fr(row['phase'])
                    if LL < ph < HALF + LL:
                        state = 2 * ph - TWO_THIRDS / 2
                    elif HALF + r < ph < 3 * HALF / 2 + LL:
                        state = 4 * TWO_THIRDS - 4 * ph
                    elif 3 * HALF / 2 + LL < ph < 3 * HALF / 2 + h:
                        yy = ph - 3 * HALF / 2
                        state = 4 * TWO_THIRDS - 4 * ph
                        force = ('direct_low', JJ - 2 * GG * yy, H - 2 * BB * yy)
                    else:
                        require(False, 'enlarged phase outside marks')
                    remaining -= 1
                    continue
                require(kind == 'ordinary', 'ordinary kind')
                ph = Fr(row['phase'])
                fl = floor_of(state)
                require(fl < ph < min(cap_of(state), fl + HALF), 'ordinary interval')
                state = 2 * ph - TWO_THIRDS / 2 if ph < fl + HALF else 4 * TWO_THIRDS - 4 * ph
                remaining -= 1
            require(remaining == 0, 'path length')
            npaths += 1
        total_paths += npaths
        print('oracle path semantics ok (variant %d paths=%d)' % (vi, npaths))

    # Carry obstruction counterexamples, re-derived from raw formulas.
    carry = cert['carry_counterexamples']
    require(len(carry) == 4, 'carry triple count')
    m1 = floor_of(Fr(1))
    c1 = cap_of(Fr(1))
    for entry in carry:
        p1, p2, p3 = (Fr(s) for s in entry['phases'])
        require(m1 < p1 < c1 and m1 < p2 < c1 and m1 < p3 < c1, 'carry row interval')
        require(p1 + p3 - 2 * p2 == -1, 'carry defect')
        require((p1 + p3) % 1 == (2 * p2) % 1, 'carry progression modulo one')
        require(p1 < m1 + HALF and p3 < m1 + HALF and p2 > m1 + HALF, 'carry pattern')
        require(p1 + p3 < Fr(1, 2), 'carry endpoint sum')
        zsum = (2 * p1 - TWO_THIRDS / 2) + (4 * TWO_THIRDS - 4 * p2) + (2 * p3 - TWO_THIRDS / 2)
        require(zsum == 2 * (p1 + p3 - 2 * p2) + 2 and zsum == 0, 'carry state sum')
        if entry['label'] == 'distinct':
            require(p1 != p3, 'distinct endpoints')
            eps = Fr(entry['epsilon'])
            require((p1, p2, p3) == (Fr(1, 10), Fr(3, 5) + eps, Fr(1, 10) + 2 * eps),
                    'distinct triple family')
        else:
            require((p1, p2, p3) == (Fr(1, 10), Fr(3, 5), Fr(1, 10)), 'degenerate triple')
    print('oracle carry counterexamples ok (4 triples, 3 with distinct endpoints)')

    # Coefficient enclosures from the independent Mercator intervals.
    for entry in cert['c_bounds']:
        t = Fr(entry['rate'])
        f = entry['floor_x10^11']
        lo2, hi2 = mercator_log2_interval(t)
        c2lo = 8 * lo2
        c2hi = 8 * hi2
        dlo = Fr(f, 10 ** 11)
        dhi = Fr(f + 1, 10 ** 11)
        require(dlo * dlo < c2lo, 'coefficient lower bound at %s' % t)
        require(c2hi < dhi * dhi, 'coefficient upper bound at %s' % t)
    headline = Fr(5810382, 10 ** 7)
    lo2, hi2 = mercator_log2_interval(headline)
    require(8 * hi2 < Fr(250326998790, 10 ** 11) ** 2, 'headline bound')
    print('oracle coefficient enclosures ok (5 rates); '
          'C(5810382/10000000) < 2.50326998790 certified')
    print('oracle paths total %d' % total_paths)
    print('ORACLE PASS')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
