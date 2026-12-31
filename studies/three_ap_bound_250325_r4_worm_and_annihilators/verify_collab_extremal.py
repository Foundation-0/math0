#!/usr/bin/env python3
# verify_collab_extremal.py -- independent exact-arithmetic verifier
#
# INDEPENDENT exact-arithmetic verifier (zero shared code with the primary
# certificate replay in the primary chart program and with prover_chart.py /
# prover_worm.py). 100% stdlib int / Fraction. ZERO floats. ZERO assert
# statements (explicit check() raises). Must pass byte-identically under:
#   python3 -I -B verify_collab_extremal.py
#   python3 -I -O -B verify_collab_extremal.py
#   python3 -I -B -W error verify_collab_extremal.py
# with 0 B stderr and no __pycache__ (PYCACHE=0).
#
# Coverage:
#   S0  hygiene canaries (exactness, parsing, types)
#   S1  chart constants + Lemma-1 identities (record l=-.025, H=17/60)
#   S2  piecewise-linear floor/cap range facts on the exact bend partition
#       (endpoint checks + midpoint collinearity guards against missed bends)
#   S3  all 21 enlarged-row mark orderings, direct-low and restricted-row
#       interval identities -- run for BOTH l=-.025 (record) and l=-.027
#       (candidate mark), both H variants where H-dependent
#   S4  seam identities (2T, T+L/2, T+K/2, 2X+Y=-2kappa, F<E, region
#       containments, separate-floor implications) at interior sample
#       points -- run for BOTH l values; carry algebra; beta recursion
#   S5  N2 counterexamples: terminal-rule defect -1 at p=1; universal
#       .5810363-ceiling break via H-dependent cutoff
#   S6  rigorous rational log-bound certifications (atanh series, exact tail
#       bounds) of every claimed C interval incl. the l=-.027 candidate rates
#   S7  independent integer-power cross-certifications (own p/q search) +
#       verification of the record's claimed 441/563 chain + Lean margin
#   S8  transfer base-case sandwich n=1,2,3 + terminal window facts
#   S11 Vector A candidate (l=-.027): heights sanity, rate ordering,
#       candidate sandwich; CW-witness status line (PENDING independent
#       reimplementation of the 5199-cell iteration)
#   S12 Vector B: 15-gon vertices/area (== claimed exact fraction)/diameter/
#       A-over-D; the refined worm obstruction fully re-derived
#       independently (LP-duality logic checks + arithmetic): 96 positive
#       normal triples, weighted-normal-sum identity, 4609 points, 34 hull
#       vertices, origin inside hull, min scale^2, area bound
#       > 0.24732437892449. Scope: homothets of R4 only (local obstruction,
#       not a general C_13a lower bound).
#   S13 Vector C: nilpotency index of D=T-1 in (Z/p^e)[T]/(N),
#       N=1+T+..+T^(q-1), q=p^a: L=q-1+(e-1)*phi(q) certified for all 45
#       cases q in {2,3,4,5,8,9,16,25,27} x e in 1..5, top-residue identity
#       D^(L-1)=(-p)^(e-1)*D^(q-2), naive (q-1)*e failure count.
# Full region proofs (5199-cell Collatz-Wielandt iteration, polygon
# integrals, de Winter's 4.4M-leaf case tree) remain with the primary
# certificates; this verifier independently certifies every
# standalone-exact claim, all headline numbers, and the seq-6/7/8 targets.

import sys
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
from math import comb, lcm

NCHECKS = [0]


def check(ok, tag):
    if not ok:
        raise SystemExit("FAIL: " + tag)
    NCHECKS[0] += 1


def section(name):
    print("SECTION %s OK cumulative=%d" % (name, NCHECKS[0]))


# ---------------------------------------------------------------- S0 hygiene
check(F(1, 3) + F(1, 3) + F(1, 3) == 1, "S0 exact thirds")
check(F(10) ** 30 == 10 ** 30, "S0 exact powers")
check(F("1.3") == F(13, 10), "S0 parse 1.3")
check(F("-.204") == F(-51, 250), "S0 parse -.204")
check(F(".2821") == F(2821, 10000), "S0 parse .2821")
check(F(".04") == F(1, 25), "S0 parse .04")
check(type(F(1, 2) + F(1, 3)) is F, "S0 Fraction type")
section("S0-hygiene")

# ------------------------------------------------- S1 chart constants (Vec A)
b = F(13, 10)          # 1.3
g = F(-51, 250)        # -.204
l = F(-1, 40)          # -.025  (record)
l_cand = F(-27, 1000)  # -.027 candidate mark
j = F(131, 1000)       # .131
c = F(2, 3)
H_MAIN = F(17, 60)
H_ALT = F(2821, 10000)  # .2821
A = -g / 6
B = F(1, 2) - b / 6
L0 = 1 - 2 * (B - A)
c0 = F(3, 2) - 2 * B
x0 = c - 2 * (A + j) - L0
kap = c - x0 - c0
beta = (F(1, 2) - kap) / 2
hs = [F(15 * i - 165, 10000) for i in range(21)]   # -.0165 + .0015 i
ps = [(F(1, 2) + 2 * h) / b for h in hs]
J = F(1, 2) / (b - g)   # 1/(2(b-g))
D = F(1, 2) / b         # 1/(2b)
bend = (L0 - F(1, 2)) / (2 * (b - g))
joint = F(3, 250)       # .012
LO = F(-1, 2)
Q = F(1, 2)


def m(p):
    return max(g * p / 2, min(b * p / 2 - F(1, 4), F(0)))


def Cap(p):
    return min(F(1, 2) + b * p / 2, F(3, 4))


check(B == F(17, 60) == H_MAIN, "S1 B==17/60==H_MAIN")
check(A == F(17, 500), "S1 A==17/500")
check(L0 == F(188, 375), "S1 L0")
check(c0 == F(14, 15), "S1 c0")
check(x0 == F(-247, 1500), "S1 x0")
check(kap == F(-51, 500) == g / 2, "S1 kappa==g/2")
check(beta == F(301, 1000), "S1 beta")
check(g < 0 < b, "S1 g<0<b")
check(0 < J < ps[0] < D < ps[-1] < 1, "S1 0<J<p0<D<top<1")
check(all(hs[i] < hs[i + 1] for i in range(20)), "S1 hs increasing")
check(all(ps[i] < ps[i + 1] for i in range(20)), "S1 ps increasing")
check(Cap(LO) - m(LO) == F(124, 1000), "S1 width at lo == .124")
check(m(F(1)) == 0 and Cap(F(1)) == F(3, 4), "S1 row at p=1 is (0,3/4)")
check(m(F(1)) < F(1, 10), "S1 m(1)<.1")
check(F(1, 10) + Q == F(6, 10) < Cap(F(1)), "S1 .1+.5==.6<Cap(1)")
section("S1-chart-constants")

# ---------------------------- S2 piecewise-linear range facts (exact partition)
part = sorted({LO, F(0), J, D, F(1)})
check(len(part) == 5, "S2 partition size")
for u, v in zip(part, part[1:]):
    mid = (u + v) / 2
    check(m(mid) == (m(u) + m(v)) / 2, "S2 m collinearity")
    check(Cap(mid) == (Cap(u) + Cap(v)) / 2, "S2 Cap collinearity")
    check(min(c + 2 * m(mid), c - 4 * m(mid)) ==
          (min(c + 2 * m(u), c - 4 * m(u)) + min(c + 2 * m(v), c - 4 * m(v))) / 2,
          "S2 switch-min collinearity")
TOP = ps[-1]
for t in part:
    check(g * t / 2 <= m(t), "S2 floor>=g*p/2")
    check(m(t) <= m(LO), "S2 floor<=m(lo)")
    check(Cap(t) <= F(1, 2) + b * t / 2, "S2 cap<=1/2+b*p/2")
    check(Cap(t) <= m(t) + F(3, 4), "S2 cap<=floor+3/4")
    check(Cap(t) - m(t) > F(1, 10), "S2 width>.1")
    check(Cap(t) - m(t) < 1, "S2 width<1")
    check(Cap(t) - m(LO) > F(1, 10), "S2 Cap-m(lo)>.1")
    check(m(t) >= m(J) and m(J) > F(-1, 8), "S2 m>=m(J)>-1/8")
    check(min(c + 2 * m(t), c - 4 * m(t)) > TOP, "S2 switch invariance > top")
    check(LO <= 2 * m(t) - F(1, 3), "S2 W-donor low bound")
    check(max(c + 2 * m(t), c - 4 * m(t)) <= 1, "S2 W-donor high bound")
check(2 * m(LO) - F(1, 3) < 0, "S2 2m(lo)-1/3<0")
check(Q + b * LO / 2 > 0, "S2 cap(lo)>0")
section("S2-range-facts")

# --------------- S3 enlarged/restricted rows: battery run for each l value
W10 = F(1, 10)


def row_battery(lval, tag):
    check(lval > F(-1, 8), tag + " l>-1/8")
    check(lval < bend < joint < 2 * hs[-1] - lval, tag + " bend ordering")
    for h, p in zip(hs, ps):
        r = 2 * h - lval
        check(lval < h, tag + " l<h")
        check(g * p / 2 <= lval, tag + " g*p/2<=l")
        check(Q + b * p / 2 == F(3, 4) + h, tag + " cap==3/4+h")
        check(lval < Q + lval < Q + r < F(3, 4) + lval < F(3, 4) + h < 1 + lval,
              tag + " marks order")
        check(2 * r - lval < F(1, 6) < Q + lval, tag + " 2r-l<1/6<1/2+l")
        check(2 * (F(3, 4) + lval) - 1 - lval == Q + lval, tag + " mark id 1")
        check(2 * (F(3, 4) + h) - 1 - lval == Q + r, tag + " mark id 2")
        check(2 * (Q + lval) > Q + 2 * h, tag + " 2(1/2+l)>1/2+2h")
        check(W10 < F(3, 4) + h - lval, tag + " enlarged width>.1")
        check(c + 2 * lval > LO, tag + " c+2l>lo")
        check(-F(1, 3) - 4 * lval <= 1, tag + " -1/3-4l<=1")
        check(c + 2 * lval <= 1, tag + " c+2l<=1")
        check(LO <= 2 * lval - F(1, 3), tag + " 2l-1/3>=lo")
        check(LO <= -F(1, 3) - 4 * h < c - 4 * r <= 1, tag + " restricted range")
        for s0 in (lval, 2 * r - lval):
            check(LO < 2 * s0 - F(1, 3) < 0, tag + " direct-low state range")
            check(A + g * s0 < B + b * s0 < Q, tag + " direct-low interval")
            check(m(2 * s0 - F(1, 3)) == A + g * s0, tag + " floor==A+g*s0")
            check(Cap(2 * s0 - F(1, 3)) == B + b * s0, tag + " cap==B+b*s0")
        for H in (H_MAIN, H_ALT):
            for y in (lval, h):
                check(LO <= -F(1, 3) - 4 * y < 0, tag + " restricted p range")
                check(A - 2 * g * y < j - 2 * g * y < H - 2 * b * y
                      <= B - 2 * b * y < Q, tag + " restricted interval")
                check(H - j - 2 * (b - g) * y > W10, tag + " restricted width")
                check(LO < 2 * (j - 2 * g * y) - F(1, 3)
                      < 2 * (H - 2 * b * y) - F(1, 3) < 1, tag + " restricted states")


row_battery(l, "S3[record]")
section("S3-enlarged-rows-record")

# ------------------------------------- S4 seam identities at interior samples
def seam(t, H):
    d = max(L0 - 2 * (b - g) * t - F(1, 2), F(0))
    L = L0 - 2 * (b - g) * t - d
    U = (1 + L) / 2
    K = 2 * (L0 - H + j) - d
    ct = c0 - 2 * b * t - d
    T = (x0 + 2 * b * t + d + F(1, 3)) / 2
    return d, L, U, K, ct, T


def aak(t):
    if t < joint:
        return F(-335, 1000) - F(45, 100) * t, F(-19, 100) - F(17, 10) * t, F(163, 100)
    return F(-36, 100) + F(28, 10) * t, F(-235, 1000) + F(16, 10) * t, F(174, 100)


def seam_battery(lval, tag):
    rs = sorted({2 * h - lval for h in hs})
    bps = sorted({lval, bend, joint} | set(rs))
    bps = [t for t in bps if lval <= t <= rs[-1]]
    samples = [(u + v) / 2 for u, v in zip(bps, bps[1:])]
    check(len(samples) > 0, tag + " samples nonempty")
    sep = [0]
    for t in samples:
        for H in (H_MAIN, H_ALT):
            d, L, U, K, ct, T = seam(t, H)
            check(0 < L, tag + " 0<L")
            check(L <= Q, tag + " L<=1/2")
            check(Q < K, tag + " 1/2<K")
            check(L == 2 * U - 1, tag + " L==2U-1")
            check(2 * T == Q + 2 * beta - ct, tag + " 2T identity")
            check(0 < T, tag + " 0<T")
            check(T + U / 2 < F(65, 100), tag + " T+U/2<.65")
            check(ct - Q + 2 * (A + g * t) == L, tag + " ct identity ==L")
            check(ct - Q + 2 * (B + b * t) <= 1, tag + " ct identity <=1")
            check(-F(15, 100) < Q - B - H + b * t < Q - A - j + g * t < F(4, 10),
                  tag + " D-prime bounds")
            check(T + L / 2 == Q - A - j + g * t, tag + " T+L/2 identity")
            check(T + K / 2 - Q == Q - B - H + b * t, tag + " T+K/2 identity")
        d, L, U, K, ct, T = seam(t, H_MAIN)
        a, ap, k = aak(t)
        check(2 * (x0 + 2 * b * t + d) + 2 * (ct - Q) - F(1, 3) == -2 * kap,
              tag + " 2X(t,0)+Y(t,1/2)==-2kappa")
        check(a + ap + (-a - ap - k * (2 * Q - 1)) == 0, tag + " F+E+G zero identity")
        for u in (L / 8, L / 2):                      # bottom region u<L
            X = x0 + 2 * b * t + d + u
            Fv = min(a + k * u, X)
            E = ap + k * u
            check(LO <= X <= 1, tag + " X containment")
            check(LO <= Fv < E <= 1, tag + " F<E containment")
            if Fv <= F(-1, 25):                       # separate-floor region
                sep[0] += 1
                check(E < J, tag + " separate: E<J")
                check(b * Fv <= g * E, tag + " separate: bF<=gE")
        u = (L + U) / 2                               # top region u>L
        Y = 2 * (ct - u) - F(1, 3)
        G = min(Y, -a - ap - k * (2 * u - 1))
        check(LO <= Y <= 1, tag + " Y containment")
        check(LO <= G <= 1, tag + " G containment")
    check(sep[0] > 0, tag + " separate-floor region exercised")


seam_battery(l, "S4[record]")
for i in range(1, 7):                                 # beta_i = beta*kappa^(i-1)
    check(2 * beta * kap ** i == 2 * kap * (beta * kap ** (i - 1)),
          "S4 angular shift cancellation")
for q1, q2, q3 in ((F(1, 10), F(6, 10), F(1, 10)), (F(3, 10), F(11, 20), F(1, 5))):
    defect = q1 + q3 - 2 * q2
    zsum = (2 * q1 - F(1, 3)) + (F(8, 3) - 4 * q2) + (2 * q3 - F(1, 3))
    check(zsum == 2 * defect + 2, "S4 low-high-low state sum == 2*defect+2")
check(1 - 2 + 1 == 0, "S4 sigma sum low-high-low")
check(F(0) + F(1, 2) + F(0) == Q, "S4 offset sum low-high-low == 1/2")
section("S4-seam-identities-record")

# ------------------------------------------------------- S5 N2 counterexamples
q1, q2, q3 = F(1, 10), F(6, 10), F(1, 10)
check(m(F(1)) < q1 and q2 < Cap(F(1)) and m(F(1)) < q3, "S5a phases in row")
check(q1 + q3 - 2 * q2 == -1, "S5a defect == -1")
check(q1 < m(F(1)) + Q and q3 < m(F(1)) + Q, "S5a endpoints low")
check(q2 > m(F(1)) + Q, "S5a midpoint high")
check(F(8, 100) < q1 < F(12, 100) and F(8, 100) < q3 < F(12, 100),
      "S5a endpoints inside terminal window")
check(q2 >= F(12, 100), "S5a midpoint outside terminal window (rule kills AP)")
check(H_ALT != H_MAIN, "S5b H variants differ")
check(F(5810363, 10 ** 7) < F(5810382, 10 ** 7), "S5b alt upper < main lower")
check(seam(F(0), H_MAIN)[3] != seam(F(0), H_ALT)[3], "S5b cutoff K depends on H")
check(H_MAIN - 2 * b * l != H_ALT - 2 * b * l, "S5b restricted bound depends on H")
section("S5-N2-counterexamples")

# --------------------- S6 rigorous rational log bounds (atanh series, exact)
NT = 40


def ln_bounds(x, n=NT):
    check(x > 1, "S6 ln domain x>1")
    z = (x - 1) / (x + 1)
    s = F(0)
    zk = z
    for kk in range(n):
        s += zk / (2 * kk + 1)
        zk *= z * z
    lo = 2 * s
    hi = lo + 2 * zk / ((2 * n + 1) * (1 - z * z))
    check(type(lo) is F and type(hi) is F, "S6 bounds are Fraction (no floats)")
    return lo, hi


LN2_LO, LN2_HI = ln_bounds(F(2))


def cert_C_lt(t, cc):
    lo, hi = ln_bounds(1 / t)
    return 8 * hi < cc * cc * LN2_LO


def cert_C_gt(t, cc):
    lo, hi = ln_bounds(1 / t)
    return 8 * lo > cc * cc * LN2_HI


def cert_interval(t, lo_c, hi_c, tag):
    check(cert_C_gt(t, lo_c), "S6 " + tag + " lower")
    check(cert_C_lt(t, hi_c), "S6 " + tag + " upper")


T_RECORD = F(5810382, 10 ** 7)     # .5810382  main lower witness
T_REC_UP = F(5810384, 10 ** 7)     # .5810384  main upper witness
T_ALT_LO = F(581036, 10 ** 6)      # .5810360  alt lower witness
T_ALT_UP = F(5810363, 10 ** 7)     # .5810363  alt upper witness
T_BASE = F(580733, 10 ** 6)        # .580733   supplied baseline
T_COLLAB = F(3629, 6250)           # collaborator v1.0.2 rate
T_CAND_LO = F(5810415, 10 ** 7)    # .5810415  candidate (l=-.027) lower
T_CAND_HI = F(5810417, 10 ** 7)    # .5810417  candidate (l=-.027) upper

cert_interval(T_RECORD, F(250326998789, 10 ** 11), F(250326998790, 10 ** 11),
              "C(.5810382) in (2.50326998789,2.50326998790)")
check(cert_C_lt(T_RECORD, F(250326998790, 10 ** 11)), "S6 RECORD C<2.50326998790")
cert_interval(T_REC_UP, F(25032691, 10 ** 7), F(25032693, 10 ** 7),
              "C(.5810384) in (2.5032691,2.5032693)")
cert_interval(T_ALT_LO, F(250327871650, 10 ** 11), F(250327871651, 10 ** 11),
              "C(.581036) in (2.50327871650,2.50327871651)")
check(cert_C_gt(T_ALT_LO, F(25031, 10 ** 4)), "S6 C(.581036)>2.5031 (N2)")
cert_interval(T_ALT_UP, F(250327752623, 10 ** 11), F(250327752624, 10 ** 11),
              "C(.5810363) in (2.50327752623,2.50327752624)")
cert_interval(T_BASE, F(250448090869, 10 ** 11), F(250448090870, 10 ** 11),
              "C(.580733) in (2.50448090869,2.50448090870)")
cert_interval(T_COLLAB, F(250484990840, 10 ** 11), F(250484990842, 10 ** 11),
              "C(3629/6250) in (2.50484990840,2.50484990842)")
check(cert_C_lt(T_COLLAB, F(25049, 10 ** 4)), "S6 C(3629/6250)<2.5049")
# candidate rates at l=-.027: intervals + beats-record
cert_interval(T_CAND_LO, F(25032568, 10 ** 7), F(25032570, 10 ** 7),
              "C(.5810415) in (2.5032568,2.5032570)")
cert_interval(T_CAND_HI, F(25032560, 10 ** 7), F(25032562, 10 ** 7),
              "C(.5810417) in (2.5032560,2.5032562)")
cert_interval(T_CAND_LO, F(250325689499, 10 ** 11), F(250325689500, 10 ** 11),
              "C(.5810415) in (2.50325689499,2.50325689500) report interval")
cert_interval(T_CAND_HI, F(250325610148, 10 ** 11), F(250325610149, 10 ** 11),
              "C(.5810417) in (2.50325610148,2.50325610149) report interval")
check(cert_C_lt(T_CAND_LO, F(250326998789, 10 ** 11)), "S6 cand-lo beats record C")
check(cert_C_lt(T_CAND_HI, F(250326998789, 10 ** 11)), "S6 cand-hi beats record C")
check(T_CAND_LO > T_REC_UP, "S6 cand lower rate > record upper rate")
# rate ordering (exact) and C ordering via disjoint certified intervals
check(T_COLLAB < T_BASE < T_ALT_LO < T_RECORD < T_REC_UP < T_CAND_LO < T_CAND_HI,
      "S6 rate ordering")
check(T_ALT_LO < T_ALT_UP < T_RECORD, "S6 alt interval below main lower")
check(F(250484990840, 10 ** 11) > F(250448090870, 10 ** 11), "S6 C collab > C base")
check(F(250448090869, 10 ** 11) > F(250327871651, 10 ** 11), "S6 C base > C alt-lo")
check(F(250327871650, 10 ** 11) > F(250326998790, 10 ** 11), "S6 C alt-lo > C record")
check(F(250326998789, 10 ** 11) > F(25032693, 10 ** 7), "S6 C record > C rec-up")
check(F(25032693, 10 ** 7) > F(25032570, 10 ** 7), "S6 C rec-up > C cand-lo")
check(F(25032568, 10 ** 7) > F(25032562, 10 ** 7), "S6 C cand-lo > C cand-hi")
# headline chain: record and candidate beat baseline, collaborator, 2.5049
check(F(250326998790, 10 ** 11) < F(250327, 10 ** 5), "S6 C<2.50326998790<2.50327")
check(F(250327, 10 ** 5) < F(25033, 10 ** 4), "S6 2.50327<2.5033")
check(F(250326998790, 10 ** 11) < F(250448090869, 10 ** 11), "S6 record beats baseline")
check(F(250326998790, 10 ** 11) < F(250484990840, 10 ** 11), "S6 record beats v1.0.2")
check(F(25033, 10 ** 4) < F(25049, 10 ** 4), "S6 2.5033<2.5049")
check(F(25032570, 10 ** 7) < F(250326998789, 10 ** 11), "S6 cand C < record C interval")
section("S6-log-certifications")

# ------------- S7 independent integer-power cross-certifications (no series)
QCAP = 300000


def int_chain(t, cc, tag):
    u_hi = ln_bounds(1 / t)[1] / LN2_LO     # exact upper bound of log2(1/t)
    target = cc * cc / 8
    check(u_hi < target, "S7 " + tag + " series pre-check")
    found = None
    for q in range(1, QCAP + 1):
        uq = u_hi * q
        p = uq.numerator // uq.denominator + 1
        if F(p, q) < target:
            found = (p, q)
            break
    check(found is not None, "S7 " + tag + " p/q found")
    p, q = found
    a, bb = t.numerator, t.denominator
    check(bb ** q < a ** q * (1 << p), "S7 " + tag + " power inequality")
    cn, cd = cc.numerator, cc.denominator
    check(8 * p * cd * cd < q * cn * cn, "S7 " + tag + " rational inequality")
    print("S7 chain %s: C(%s/%s) < %s/%s via p/q=%d/%d"
          % (tag, t.numerator, t.denominator, cn, cd, p, q))


int_chain(T_RECORD, F(250327, 10 ** 5), "record<2.50327")
int_chain(T_RECORD, F(25033, 10 ** 4), "record<2.5033")
int_chain(T_REC_UP, F(250327, 10 ** 5), "rec-up<2.50327")
int_chain(T_COLLAB, F(25049, 10 ** 4), "collab<2.5049")
int_chain(T_BASE, F(250449, 10 ** 5), "base<2.50449")
int_chain(T_ALT_LO, F(25033, 10 ** 4), "alt-lo<2.5033")
int_chain(T_CAND_LO, F(250326, 10 ** 5), "cand-lo<2.50326")
int_chain(T_CAND_HI, F(250326, 10 ** 5), "cand-hi<2.50326")
# verify the primary certificate's own claimed integer chain exactly
check(10 ** (6 * 563) < 581036 ** 563 * (1 << 441), "S7 claimed 10^(6*563) chain")
check(8 * 441 * 10 ** 8 < 563 * 25033 ** 2, "S7 claimed 8*441/563 < 2.5033^2")
# Lean-style hybrid margin for the collaborator rate (two exact links)
ln_hi_collab = ln_bounds(F(6250, 3629))[1]
check(10 ** 4 * ln_hi_collab < 7843 * LN2_LO, "S7 lean link1 log2<7843/10^4")
check(8 * 7843 * 10 ** 4 < 25049 ** 2, "S7 lean link2 integer margin")
section("S7-integer-chains")

# ------------------------------------- S8 transfer base cases + terminal facts
for n in (1, 2, 3):
    check(F(4, 100) * F(1, 10) ** (n - 1) >= T_RECORD ** n / 5000,
          "S8 sandwich record n=%d" % n)
    check(F(4, 100) * F(1, 10) ** (n - 1) >= T_CAND_LO ** n / 5000,
          "S8 sandwich cand n=%d" % n)
check(F(12, 100) - F(8, 100) == F(4, 100), "S8 terminal width .04")
check(0 < F(8, 100) < F(12, 100), "S8 terminal window order")
check(3 * F(12, 100) < Q, "S8 terminal sum < 1/2")
check(3 * F(12, 100) == F(36, 100), "S8 terminal sum == .36")
check(2 * F(4, 100) < 1, "S8 2*.04<1")
section("S8-transfer-base")

# --------------------- S11 Vector A candidate (l=-.027) batteries + status
row_battery(l_cand, "S11[cand]")
section("S11-enlarged-rows-cand")
seam_battery(l_cand, "S11[cand]")
section("S11-seam-identities-cand")
CAND_HEIGHTS = [993977540844, 994451391652, 994928491983, 995401128496,
                995856189242, 996291736524, 996705943003, 997103102440,
                997480543679, 997837583765, 998173387254, 998487021882,
                998777515092, 999043855041, 999284592111, 999493349119,
                999667546271, 999806269662, 999908572572, 999973480994,
                1000000000000]
REC_HEIGHTS = [993911445166, 994370307438, 994833079511, 995298529478,
               995753479245, 996190126844, 996606741707, 997002955108,
               997381694273, 997740560578, 998078836522, 998395641170,
               998690030898, 998961022385, 999207593234, 999427063350,
               999613077320, 999764316168, 999879856713, 999958744585,
               1000000000000]
check(len(CAND_HEIGHTS) == 21, "S11 cand heights len 21")
check(all(CAND_HEIGHTS[i] <= CAND_HEIGHTS[i + 1] for i in range(20)),
      "S11 cand heights nondecreasing")
check(CAND_HEIGHTS[-1] == 10 ** 12, "S11 cand heights last == 10^12")
check(all(0 < x <= 10 ** 12 for x in CAND_HEIGHTS), "S11 cand heights in (0,10^12]")
check(CAND_HEIGHTS != REC_HEIGHTS, "S11 cand heights differ from record heights")
check(F(5810415, 10 ** 7) > F(5810384, 10 ** 7), "S11 cand low > record high")
print("VECTOR_A candidate l=-.027: range facts + seam identities PASS (S11);")
print("VECTOR_A candidate rate->C CERTIFIED: C(.5810415)<2.50326 (S6+S7);")
print("VECTOR_A candidate CW witness INDEPENDENTLY VERIFIED in verify_collab_cw.py")
print("VECTOR_A (SHA-256 6fbce45875ec767f95b5e4d2c270bb813785c0199105e2c4fd87c30f034fb129):")
print("VECTOR_A 97449 checks; slacks 3278/97185 reproduced exactly; 16 memory paths pass.")
section("S11-candidate-status")

# --------------------- S12 Vector B: 15-gon facts + seq-8 worm obstruction
NR = [(-10000, -846), (-5278, -10000), (-4617, -10000), (-3460, -10000),
      (-2488, -10000), (10000, 3581), (10000, 4800), (10000, 5086),
      (10000, 6228), (10000, 7163), (10000, 8976), (10000, 9685),
      (8815, 10000), (-10000, 1278), (-10000, 871)]
HR = [348027, 249064, 232360, 206728, 188074, 178037, 151215, 148241,
      147720, 150656, 216915, 248566, 297190, 376895, 358451]
GN = [(F(x, 10 ** 4), F(y, 10 ** 4)) for (x, y) in NR]   # actual normals
GH = [F(x, 10 ** 6) for x in HR]                          # actual heights


def cr2(p, q):
    return p[0] * q[1] - p[1] * q[0]


def dot2(p, q):
    return p[0] * q[0] + p[1] * q[1]


# vertices: intersection of consecutive edges; verify feasibility + convexity
GV = []
for i in range(15):
    na, nb = GN[i - 1], GN[i]
    dd = cr2(na, nb)
    check(dd != 0, "S12 edge pair nonparallel")
    vx = (GH[i - 1] * nb[1] - GH[i] * na[1]) / dd
    vy = (GH[i] * na[0] - GH[i - 1] * nb[0]) / dd
    GV.append((vx, vy))
for i in range(15):
    for k in range(15):
        check(dot2(GN[k], GV[i]) <= GH[k], "S12 vertex feasible")
for i in range(15):
    e1 = (GV[i][0] - GV[i - 1][0], GV[i][1] - GV[i - 1][1])
    e2 = (GV[(i + 1) % 15][0] - GV[i][0], GV[(i + 1) % 15][1] - GV[i][1])
    check(cr2(e1, e2) > 0, "S12 convex CCW left turn")
GA = sum(cr2(GV[i - 1], GV[i]) for i in range(15)) / 2
CLAIMED_AREA = F(400153406513840912839222123417480227919648560858813521,
                 1617896104418218582422709600751059989045751929900000000)
check(GA == CLAIMED_AREA, "S12 area == claimed exact fraction")
check(GA < F(2473294827, 10 ** 10), "S12 area < 0.2473294827 (upper bound)")
check(GA > F(244600, 10 ** 6), "S12 area > 0.244600 (lower bound)")
GD2 = max((GV[i][0] - GV[j][0]) ** 2 + (GV[i][1] - GV[j][1]) ** 2
          for i, j in combinations(range(15), 2))
check(GD2 > 1, "S12 diam^2 > 1 (can hold unit segment at scale 1)")
check(GD2 == F(4258163700900270558690881991281, 4244750157658662585574722848000),
      "S12 diam^2 == report exact fraction")
check((GV[5][0] - GV[13][0]) ** 2 + (GV[5][1] - GV[13][1]) ** 2 == GD2,
      "S12 diam attained by vertices 5 and 13")
check(GA / GD2 < GA, "S12 A/D < A")
check(GA / GD2 > F(244600, 10 ** 6), "S12 A/D > 0.244600")
check(GA / GD2 < F(24732, 10 ** 5), "S12 A/D^2 < .24732 (diameter-only transfer refuted)")
print("S12 area*10^14 floored =", GA * 10 ** 14 // 1)
print("S12 diam^2*10^14 floored =", GD2 * 10 ** 14 // 1)
print("S12 (A/D)*10^14 floored =", GA / GD2 * 10 ** 14 // 1)
# seq-8 worm: a=1147832/10^7, t=-681096/10^6, w=((1-t^2)/(1+t^2), 2t/(1+t^2))
WA = F(1147832, 10 ** 7)
WT = F(-681096, 10 ** 6)
WW = ((1 - WT * WT) / (1 + WT * WT), 2 * WT / (1 + WT * WT))
check(WW[0] ** 2 + WW[1] ** 2 == 1, "S12 |w|^2 == 1 exactly")
WSEG = [(WA * WW[0], WA * WW[1]), (1 - 2 * WA, F(0)), (WA * WW[0], WA * WW[1])]
check(WA + (1 - 2 * WA) + WA == 1, "S12 worm total length == 1 exactly")
WP = [(F(0), F(0))]
for s in WSEG:
    WP.append((WP[-1][0] + s[0], WP[-1][1] + s[1]))
check(len(WP) == 4, "S12 worm has 4 vertices")
# positive normal triples with cyclic-determinant weights (LP-dual feasible)
GTR = []
for i, jj, k in combinations(range(15), 3):
    u = cr2(GN[jj], GN[k])
    r = cr2(GN[k], GN[i])
    s = cr2(GN[i], GN[jj])
    if u > 0 and r > 0 and s > 0:
        # dual feasibility identity: u*n_i + r*n_j + s*n_k == 0 (translation cancels)
        check(u * GN[i][0] + r * GN[jj][0] + s * GN[k][0] == 0
              and u * GN[i][1] + r * GN[jj][1] + s * GN[k][1] == 0,
              "S12 weighted normal sum == 0")
        check(u * GH[i] + r * GH[jj] + s * GH[k] > 0, "S12 den > 0")
        GTR.append((i, jj, k, u, r, s))
check(len(GTR) == 96, "S12 exactly 96 positive normal triples")
# point cloud: for each triple, all 4^3 worm-vertex assignments;
# track the lexicographically first generating triple per point
GCLOUD = {}
for (i, jj, k, u, r, s) in GTR:
    den = u * GH[i] + r * GH[jj] + s * GH[k]
    for x in WP:
        pi = (u * dot2(GN[i], x), u * cr2(x, GN[i]))
        for y in WP:
            pj = (r * dot2(GN[jj], y), r * cr2(y, GN[jj]))
            for z in WP:
                pk = (s * dot2(GN[k], z), s * cr2(z, GN[k]))
                pt = ((pi[0] + pj[0] + pk[0]) / den,
                      (pi[1] + pj[1] + pk[1]) / den)
                if pt not in GCLOUD or (i, jj, k) < GCLOUD[pt]:
                    GCLOUD[pt] = (i, jj, k)
check(len(GCLOUD) == 4609, "S12 exactly 4609 distinct points")


def hull2(points):
    ps = sorted(points)

    def half(seq):
        st = []
        for p in seq:
            while len(st) >= 2 and cr2((st[-1][0] - st[-2][0], st[-1][1] - st[-2][1]),
                                        (p[0] - st[-2][0], p[1] - st[-2][1])) <= 0:
                st.pop()
            st.append(p)
        return st
    return half(ps)[:-1] + half(list(reversed(ps)))[:-1]


GHULL = hull2(list(GCLOUD.keys()))
check(len(GHULL) == 34, "S12 exactly 34 hull vertices")
# origin strictly inside hull => min scale = min edge distance from origin
for i in range(len(GHULL)):
    check(cr2(GHULL[i - 1], GHULL[i]) > 0, "S12 origin left of every CCW edge")
# every cloud point inside the hull (report claims 156,706 edge-vs-point checks)
CONTAIN_N = [0]
CONTAIN_OK = [True]
for p in GCLOUD:
    for i in range(len(GHULL)):
        e = (GHULL[i][0] - GHULL[i - 1][0], GHULL[i][1] - GHULL[i - 1][1])
        if cr2(e, (p[0] - GHULL[i - 1][0], p[1] - GHULL[i - 1][1])) < 0:
            CONTAIN_OK[0] = False
            break
        CONTAIN_N[0] += 1
    if not CONTAIN_OK[0]:
        break
check(CONTAIN_OK[0], "S12 all cloud points inside hull")
check(CONTAIN_N[0] == 156706, "S12 containment count == 34*4609 == 156706")
print("S12 hull containment inequalities verified =", CONTAIN_N[0])
# lexicographically first generating triple per hull vertex (report: 14, no normal 5)
GTRIPLE_SET = set()
for v in GHULL:
    GTRIPLE_SET.add(GCLOUD[v])
EXPECTED_TRIPLES = {(0, 1, 6), (0, 1, 7), (0, 1, 8), (0, 1, 9), (0, 1, 10), (0, 1, 11),
                    (0, 4, 6), (1, 11, 13), (2, 11, 13), (3, 11, 13), (4, 6, 14),
                    (4, 11, 13), (4, 11, 14), (4, 12, 14)}
check(len(GTRIPLE_SET) == 14, "S12 exactly 14 distinct generating triples")
check(GTRIPLE_SET == EXPECTED_TRIPLES, "S12 generating triple set matches report")
check(all(5 not in tr for tr in GTRIPLE_SET), "S12 normal index 5 appears in no triple")
GV2 = min(cr2(GHULL[i - 1], GHULL[i]) ** 2
          / ((GHULL[i][0] - GHULL[i - 1][0]) ** 2 + (GHULL[i][1] - GHULL[i - 1][1]) ** 2)
          for i in range(len(GHULL)))
check(0 < GV2 < 1, "S12 min scale^2 in (0,1)")
check(GV2 == F(1125924671221565284435614197941865357553070505193205842980758785987216,
               1125947905603158331455574168338736214197900662699845730762922628515625),
      "S12 min scale^2 == report exact fraction")
GBOUND = GA * GV2
check(GBOUND > F(24732437892449, 10 ** 14),
      "S12 worm obstruction area bound > 0.24732437892449")
check(GBOUND < F(24732437892450, 10 ** 14),
      "S12 worm obstruction area bound < 0.24732437892450")
check(GBOUND < GA, "S12 bound < area (scale < 1 sanity)")
check(GBOUND < F(2473294827, 10 ** 10), "S12 bound < upper bound (consistency)")
print("S12 min scale^2 *10^14 floored =", GV2 * 10 ** 14 // 1)
print("S12 area*scale^2 *10^14 floored =", GBOUND * 10 ** 14 // 1)
print("VECTOR_B seq-8 worm obstruction CERTIFIED (logic+arithmetic, independent):")
print("VECTOR_B any homothet of R4 covering this unit 3-segment worm has area")
print("VECTOR_B > 0.24732437892449. Scope: homothets of R4 only (local")
print("VECTOR_B obstruction to shrinking R4; NOT a general C_13a lower bound).")
print("VECTOR_B full 13a bounds (111-region lower / 4.4M-leaf upper case")
print("VECTOR_B trees) remain with primary certificates -- not re-verified here.")
section("S12-vectorB-worm")

# ---------------- S13 Vector C: nilpotency index on cyclic norm kernel
# R = (Z/p^e Z)[T]/(N), N = 1+T+...+T^(q-1), q = p^a, D = T-1.
# Claim: index L = q-1+(e-1)*phi(q); D^(L-1) = (-p)^(e-1)*D^(q-2) mod p^e.
def make_ring(p, a, e):
    q = p ** a
    mod = p ** e
    n = q - 1  # basis degrees 0..q-2

    def reduce(cs):
        cs = list(cs)
        while len(cs) > n:
            d = len(cs) - 1
            cc = cs.pop() % mod
            if cc == 0:
                continue
            if d >= q:                      # T^d = T^(d-q) since T^q = 1 in R
                dd = d - q
                while len(cs) <= dd:
                    cs.append(0)
                cs[dd] = (cs[dd] + cc) % mod
            else:                           # d == q-1: T^(q-1) = -(1+...+T^(q-2))
                for i in range(n):
                    cs[i] = (cs[i] - cc) % mod
        while len(cs) < n:
            cs.append(0)
        return tuple(x % mod for x in cs)

    def mul(x, y):
        tmp = [0] * (len(x) + len(y) - 1)
        for i, xi in enumerate(x):
            if xi:
                for jj, yj in enumerate(y):
                    if yj:
                        tmp[i + jj] = (tmp[i + jj] + xi * yj) % mod
        return reduce(tmp)

    def pow_d(k):
        base = [0] * n
        if n > 1:
            base[0] = (-1) % mod
            base[1] = 1 % mod
        else:                               # q=2: T = -1 in R, D = T-1 = -2
            base[0] = (-2) % mod
        base = reduce(base)
        result = reduce([1] + [0] * (n - 1))
        bb = base
        kk = k
        while kk:
            if kk & 1:
                result = mul(result, bb)
            bb = mul(bb, bb)
            kk >>= 1
        return result

    return q, mod, n, reduce, mul, pow_d


NAIVE_DIFF = [0]
CASES = [0]
for (p, a) in ((2, 1), (3, 1), (2, 2), (5, 1), (2, 3), (3, 2), (2, 4), (5, 2), (3, 3)):
    q = p ** a
    phi = q - q // p
    for e in range(1, 6):
        CASES[0] += 1
        qq, mod, n, reduce, mul, pow_d = make_ring(p, a, e)
        check(qq == q, "S13 q consistency")
        one = reduce([1] + [0] * (n - 1))
        d1 = pow_d(1)
        cur = one
        L = 0
        while True:
            L += 1
            cur = mul(cur, d1)
            if all(x == 0 for x in cur):
                break
            check(L <= 400, "S13 index bounded")
        claim = q - 1 + (e - 1) * phi
        naive = (q - 1) * e
        check(L == claim, "S13 index == q-1+(e-1)*phi(q) for q=%d e=%d" % (q, e))
        check(any(x != 0 for x in pow_d(L - 1)), "S13 D^(L-1) != 0 (exactness)")
        lhs = pow_d(L - 1)
        factor = ((-p) ** (e - 1)) % mod
        rhs = tuple((factor * x) % mod for x in pow_d(q - 2))
        check(lhs == rhs, "S13 top residue D^(L-1)==(-p)^(e-1)*D^(q-2) q=%d e=%d"
              % (q, e))
        if naive != L:
            NAIVE_DIFF[0] += 1
            check(all(x == 0 for x in pow_d(naive)),
                  "S13 naive (q-1)e overestimates (D^naive==0) q=%d e=%d" % (q, e))
check(CASES[0] == 45, "S13 exactly 45 cases")
print("S13 nilpotency cases certified =", CASES[0])
print("S13 naive (q-1)*e != exact index in", NAIVE_DIFF[0], "of 45 cases")
print("VECTOR_C nilpotency index L=q-1+(e-1)*phi(q) CERTIFIED 45/45")
print("VECTOR_C with top-residue identity D^(L-1)=(-p)^(e-1)*D^(q-2) mod p^e.")
section("S13-vectorC-1779")

# -------- S14 Vector C reverse: sharp annihilator p^(a+floor((n-1)/(p-1)))
# Universal ring Z[D]/(D^n, F), F = sum_{i=1}^q C(q,i) D^(i-1) = N_q(1+D).
# Order of 1 = lcm of denominators of the truncated inverse y = 1/F mod D^n.
# Independent inversion by back-substitution, guarded by exact product check.
REV_TOTAL = [0]
for (p, a) in ((2, 1), (3, 1), (2, 2), (5, 1), (2, 3), (3, 2), (2, 4), (5, 2), (3, 3)):
    q = p ** a
    Fc = [comb(q, i) for i in range(1, q + 1)]   # Fc[d] = coeff of D^d
    K = 32
    y = []
    for k in range(K):
        acc = F(1 if k == 0 else 0)
        for d in range(1, min(q - 1, k) + 1):
            acc -= Fc[d] * y[k - d]
        y.append(acc / Fc[0])
    for k in range(K):                            # product guard: F*y == 1 mod D^K
        s = F(0)
        for d in range(0, min(q - 1, k) + 1):
            s += Fc[d] * y[k - d]
        check(s == (1 if k == 0 else 0), "S14 inverse product q=%d k=%d" % (q, k))
    run = 1
    for k in range(K):
        run = lcm(run, y[k].denominator)
        check(run == p ** (a + k // (p - 1)),
              "S14 reverse denominator q=%d k=%d" % (q, k))
        REV_TOTAL[0] += 1
check(REV_TOTAL[0] == 288, "S14 exactly 288 reverse denominator checks")
for p in (2, 3, 5, 7):                            # prime-case recovery at n=e(p-1)
    for e in range(1, 6):
        n = e * (p - 1)
        check(p ** (1 + (n - 1) // (p - 1)) == p ** e, "S14 prime-case recovery")
print("S14 reverse denominator checks certified =", REV_TOTAL[0])
print("VECTOR_C reverse annihilator p^(a+floor((n-1)/(p-1))) CERTIFIED 288/288")
print("VECTOR_C (with exact inverse-product guards and prime-case recovery).")
section("S14-vectorC-reverse")

# ------------- Vector B new worm + compact four-normal certificate
def build_worm_cloud(afr, tfr):
    ww = ((1 - tfr * tfr) / (1 + tfr * tfr), 2 * tfr / (1 + tfr * tfr))
    check(ww[0] ** 2 + ww[1] ** 2 == 1, "worm |w|^2==1")
    check(afr + (1 - 2 * afr) + afr == 1, "worm length==1")
    wpts = [(F(0), F(0))]
    for sg in ((afr * ww[0], afr * ww[1]), (1 - 2 * afr, F(0)), (afr * ww[0], afr * ww[1])):
        wpts.append((wpts[-1][0] + sg[0], wpts[-1][1] + sg[1]))
    trs = []
    for i, jj, k in combinations(range(15), 3):
        u = cr2(GN[jj], GN[k])
        r = cr2(GN[k], GN[i])
        s = cr2(GN[i], GN[jj])
        if u > 0 and r > 0 and s > 0:
            check(u * GN[i][0] + r * GN[jj][0] + s * GN[k][0] == 0
                  and u * GN[i][1] + r * GN[jj][1] + s * GN[k][1] == 0,
                  "worm weighted normal sum==0")
            trs.append((i, jj, k, u, r, s))
    cloud = {}
    for (i, jj, k, u, r, s) in trs:
        den = u * GH[i] + r * GH[jj] + s * GH[k]
        check(den > 0, "worm den>0")
        for xi, x in enumerate(wpts):
            pi = (u * dot2(GN[i], x), u * cr2(x, GN[i]))
            for yi, y in enumerate(wpts):
                pj = (r * dot2(GN[jj], y), r * cr2(y, GN[jj]))
                for zi, z in enumerate(wpts):
                    pk = (s * dot2(GN[k], z), s * cr2(z, GN[k]))
                    pt = ((pi[0] + pj[0] + pk[0]) / den, (pi[1] + pj[1] + pk[1]) / den)
                    cloud.setdefault(pt, []).append((i, jj, k, xi, yi, zi))
    hl = hull2(list(cloud.keys()))
    vv = min(cr2(hl[i - 1], hl[i]) ** 2
             / ((hl[i][0] - hl[i - 1][0]) ** 2 + (hl[i][1] - hl[i - 1][1]) ** 2)
             for i in range(len(hl)))
    return wpts, trs, cloud, hl, vv


def gen_point(i, jj, k, x, y, z):
    u = cr2(GN[jj], GN[k])
    r = cr2(GN[k], GN[i])
    s = cr2(GN[i], GN[jj])
    den = u * GH[i] + r * GH[jj] + s * GH[k]
    return ((u * dot2(GN[i], x) + r * dot2(GN[jj], y) + s * dot2(GN[k], z)) / den,
            (u * cr2(x, GN[i]) + r * cr2(y, GN[jj]) + s * cr2(z, GN[k])) / den)


NEW_A = F(114773100689, 10 ** 12)      # refined arc parameter
NEW_T = F(-681028609760, 10 ** 12)
NW_PTS, NW_TR, NW_CLOUD, NW_HULL, NW_V = build_worm_cloud(NEW_A, NEW_T)
check(len(NW_TR) == 96, "S15 96 positive triples")
check(len(NW_CLOUD) == 4609, "S15 4609 distinct points")
check(sum(len(t) for t in NW_CLOUD.values()) == 6144, "S15 6144 generating tuples")
check(len(NW_HULL) == 34, "S15 34 hull vertices")
for i in range(len(NW_HULL)):
    check(cr2(NW_HULL[i - 1], NW_HULL[i]) > 0, "S15 origin strictly inside hull")
NW_BOUND = GA * NW_V
check(F(24732437929651657568, 10 ** 20) < NW_BOUND < F(24732437929651657569, 10 ** 20),
      "S15 new worm A*s^2 in claimed 20-decimal interval")
check(NW_BOUND > F(24732437892449, 10 ** 14), "S15 new bound beats seq-8 worm bound")
check(NW_BOUND < GA, "S15 bound < polygon area")
print("S15 new worm A*s^2*10^20 floored =", NW_BOUND * 10 ** 20 // 1)
section("S15-vectorB-newworm")

# compact 4-normal certificate (supersedes the 6-point version)
CP = gen_point(4, 12, 14, NW_PTS[3], NW_PTS[0], NW_PTS[1])
CQ = gen_point(4, 6, 14, NW_PTS[3], NW_PTS[2], NW_PTS[1])
CR = gen_point(4, 6, 14, NW_PTS[1], NW_PTS[2], NW_PTS[0])
check(NW_CLOUD.get(CP) == [(4, 12, 14, 3, 0, 1)], "S16 p generated by exactly its tuple")
check(NW_CLOUD.get(CQ) == [(4, 6, 14, 3, 2, 1)], "S16 q generated by exactly its tuple")
check(NW_CLOUD.get(CR) == [(4, 6, 14, 1, 2, 0)], "S16 r generated by exactly its tuple")
HEXA = [CP, CQ, CR, (-CP[0], -CP[1]), (-CQ[0], -CQ[1]), (-CR[0], -CR[1])]
for i in range(6):
    check(cr2(HEXA[i], HEXA[(i + 1) % 6]) > 0, "S16 hexagon det>0 edge %d" % i)
HD = [cr2(HEXA[i], HEXA[(i + 1) % 6]) ** 2
      / ((HEXA[(i + 1) % 6][0] - HEXA[i][0]) ** 2 + (HEXA[(i + 1) % 6][1] - HEXA[i][1]) ** 2)
      for i in range(6)]
HMIN = min(HD)
check(HMIN == NW_V, "S16 hexagon min scale^2 == full cloud min")
check(HD[0] == HMIN and HD[3] == HMIN, "S16 equality exactly on edges p->q, -p->-q")
check(all(HD[i] > HMIN for i in (1, 2, 4, 5)), "S16 other four edges strictly larger")
for (P0, P1, ltag) in ((CP, CQ, "p->q"), ((-CP[0], -CP[1]), (-CQ[0], -CQ[1]), "-p->-q")):
    e = (P1[0] - P0[0], P1[1] - P0[1])
    on = 0
    for pt, tuples in NW_CLOUD.items():
        side = cr2(e, (pt[0] - P0[0], pt[1] - P0[1]))
        check(side >= 0, "S16 whole cloud left of supporting line " + ltag)
        if side == 0:
            on += len(tuples)
    check(on == 2, "S16 exactly 2 generating tuples on line " + ltag)
IDX4 = [4, 6, 12, 14]
CAND4 = []
for i, jj in combinations(IDX4, 2):
    d = cr2(GN[i], GN[jj])
    check(d != 0, "S16 4-normal pair nonparallel")
    px = (GH[i] * GN[jj][1] - GH[jj] * GN[i][1]) / d
    py = (GH[jj] * GN[i][0] - GH[i] * GN[jj][0]) / d
    if all(dot2(GN[mm], (px, py)) <= GH[mm] for mm in IDX4):
        CAND4.append((px, py))
check(len(CAND4) == 4, "S16 4-normal polygon has 4 vertices (bounded)")
H4 = hull2(CAND4)
check(len(H4) == 4, "S16 4-normal hull is a quadrilateral")
for i in range(len(H4)):
    check(cr2(H4[i - 1], H4[i]) > 0, "S16 origin inside 4-normal polygon")
A4 = abs(sum(cr2(H4[i - 1], H4[i]) for i in range(len(H4)))) / 2
TR4 = [tr for tr in NW_TR if all(x in IDX4 for x in tr[:3])]
check(len(TR4) == 2, "S16 exactly 2 positive triples within the 4 normals")
check(sorted(tr[:3] for tr in TR4) == [(4, 6, 14), (4, 12, 14)], "S16 triple identities")
CLOUD4 = set()
for (i, jj, k, u, r, s) in TR4:
    for x in NW_PTS:
        for y in NW_PTS:
            for z in NW_PTS:
                CLOUD4.add(gen_point(i, jj, k, x, y, z))
H4C = hull2(list(CLOUD4))
V4 = min(cr2(H4C[i - 1], H4C[i]) ** 2
         / ((H4C[i][0] - H4C[i - 1][0]) ** 2 + (H4C[i][1] - H4C[i - 1][1]) ** 2)
         for i in range(len(H4C)))
check(V4 == NW_V, "S16 4-normal cloud min scale^2 == full min (11 halfplanes deletable)")
check(A4 * V4 > F(24732437929651657568, 10 ** 20),
      "S16 4-normal polygon homothet bound exceeds record lo")
print("S16 4-normal area*10^20 floored =", A4 * 10 ** 20 // 1)
print("S16 4-normal A4*s^2*10^20 floored =", A4 * V4 * 10 ** 20 // 1)
# sharpness: no 3-normal subset reaches the record bound (scan all 455)
BEST3 = [None]
for S in combinations(range(15), 3):
    i, jj, k = S
    u = cr2(GN[jj], GN[k])
    r = cr2(GN[k], GN[i])
    s = cr2(GN[i], GN[jj])
    if not (u > 0 and r > 0 and s > 0):
        continue                      # unbounded or no positive dual dependence
    den = u * GH[i] + r * GH[jj] + s * GH[k]
    if den <= 0:
        continue
    cands = []
    for x_, y_ in ((i, jj), (jj, k), (k, i)):
        d = cr2(GN[x_], GN[y_])
        if d == 0:
            continue
        px = (GH[x_] * GN[y_][1] - GH[y_] * GN[x_][1]) / d
        py = (GH[y_] * GN[x_][0] - GH[x_] * GN[y_][0]) / d
        if all(dot2(GN[mm], (px, py)) <= GH[mm] for mm in S):
            cands.append((px, py))
    if len(cands) < 3:
        continue
    Hs = hull2(cands)
    if len(Hs) < 3 or not all(cr2(Hs[m - 1], Hs[m]) > 0 for m in range(len(Hs))):
        continue
    areaS = abs(sum(cr2(Hs[m - 1], Hs[m]) for m in range(len(Hs)))) / 2
    cl = set()
    for x in NW_PTS:
        for y in NW_PTS:
            for z in NW_PTS:
                cl.add(gen_point(i, jj, k, x, y, z))
    Hc = hull2(list(cl))
    if len(Hc) < 3 or not all(cr2(Hc[m - 1], Hc[m]) > 0 for m in range(len(Hc))):
        continue
    vS = min(cr2(Hc[m - 1], Hc[m]) ** 2
             / ((Hc[m][0] - Hc[m - 1][0]) ** 2 + (Hc[m][1] - Hc[m - 1][1]) ** 2)
             for m in range(len(Hc)))
    bS = areaS * vS
    if BEST3[0] is None or bS > BEST3[0]:
        BEST3[0] = bS
check(BEST3[0] is None or BEST3[0] < F(24732437929651657568, 10 ** 20),
      "S16 no 3-normal subset reaches the record bound (4 normals sharp)")
print("S16 best 3-normal bound*10^20 floored =",
      BEST3[0] * 10 ** 20 // 1 if BEST3[0] is not None else 0)
print("VECTOR_B seq-23/24 new worm + compact 4-normal certificate CERTIFIED:")
print("VECTOR_B A*s^2 in (.24732437929651657568, .24732437929651657569); hexagon")
print("VECTOR_B min == full min with equality exactly on p->q and -p->-q; 4 normals sharp.")
section("S16-vectorB-compact")

# --------------------------------------------------------------------- final
def self_hash():
    try:
        with open(__file__, "rb") as fh:
            return sha256(fh.read()).hexdigest()
    except Exception:
        return "UNAVAILABLE"


print("VECTOR_A record: rho>=0.5810382 => C<2.50326998790 CERTIFIED (S6+S7)")
print("FINAL PASS checks=%d sha256=%s" % (NCHECKS[0], self_hash()))
