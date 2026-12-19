"""Generate data.txt: positive records from exact orbit computation plus
single-mutation negative controls.  Integers only.

Record grammar (whitespace separated, '#' comments):
  ID EXPECT ORB c d K elist dmod      orbit of c/d hits numerator 1 at exactly step K;
                                      elist = reduced centred errors e_0..e_{K-1} ('-' if K=0);
                                      dmod = final reduced denominator mod 1000000007
  ID EXPECT RUN c d N L ell           steps N..N+L-1 are maximal run of (e=-1, no reduction);
                                      ell prime, ell | a_N, and L < ell
  ID EXPECT SYL k a1..ak P Q          a strictly increasing, a_k >= 2,
                                      sum_{i<k} 1/a_i + 1/(a_k - 1) = P/Q in lowest terms
  ID EXPECT CEX c d                   claim: orbit of c/d never reaches numerator 1
                                      (the checkers can only refute this within the cap)
"""
import sys
from math import gcd

MOD = 1000000007


def orbit(c, d, cap=64):
    es, gs, as_ = [], [], []
    n = 0
    while c != 1 and n < cap:
        e = d % c
        if 2 * e > c:
            e -= c
        a = (d - e) // c + 1
        num, den = c - e, d * a
        g = gcd(num, den)
        es.append(e)
        gs.append(g)
        as_.append(a)
        c, d = num // g, den // g
        n += 1
    return c == 1, n, es, gs, as_, d


def spf(n, bound=2000):
    f = 2
    while f * f <= n and f <= bound:
        if n % f == 0:
            return f
        f += 1
    return n if f * f > n else None


def runs(es, gs):
    out = []
    i = 0
    while i < len(es):
        if es[i] == -1 and gs[i] == 1:
            j = i
            while j < len(es) and es[j] == -1 and gs[j] == 1:
                j += 1
            out.append((i, j - i))
            i = j
        else:
            i += 1
    return out


def orb_rec(c, d):
    ok, k, es, gs, as_, dfin = orbit(c, d)
    el = ",".join(str(e) for e in es) if es else "-"
    return ok, k, el, dfin % MOD, es, gs, as_


def main():
    out = []
    pos = 0
    neg = 0

    def add(expect, body):
        nonlocal pos, neg
        if expect == "ACCEPT":
            pos += 1
            out.append(f"P{pos:02d} ACCEPT {body}")
        else:
            neg += 1
            out.append(f"N{neg:02d} REJECT {body}")

    starts = [(1, 2), (2, 3), (3, 7), (5, 6), (4, 13), (3, 179), (7, 61), (11, 97),
              (2, 5), (13, 257), (5, 121), (17, 300),
              (149, 278), (96, 181), (32, 377), (6, 397), (251, 311), (131, 247), (3, 2879)]
    run_recs = []
    for c, d in starts:
        if gcd(c, d) != 1:
            continue
        ok, k, el, dm, es, gs, as_ = orb_rec(c, d)
        if not ok:
            continue
        add("ACCEPT", f"ORB {c} {d} {k} {el} {dm}")
        for (N, L) in runs(es, gs):
            ell = spf(as_[N])
            if L >= 2 and ell is not None:
                run_recs.append((c, d, N, L, ell, es, gs, as_))
    for (c, d, N, L, ell, es, gs, as_) in run_recs[:9]:
        add("ACCEPT", f"RUN {c} {d} {N} {L} {ell}")

    sylv = []
    for a in ([2], [3], [2, 4], [3, 5, 9], [2, 3, 11], [4, 13, 157, 24493]):
        P, Q = 0, 1
        for x in a[:-1]:
            P, Q = P * x + Q, Q * x
        P, Q = P * (a[-1] - 1) + Q, Q * (a[-1] - 1)
        g = gcd(P, Q)
        sylv.append((a, P // g, Q // g))
    for a, P, Q in sylv:
        add("ACCEPT", f"SYL {len(a)} {' '.join(map(str, a))} {P} {Q}")

    # ---- negative controls (single mutations) ----
    ok, k, el, dm, es, gs, as_ = orb_rec(3, 179)
    els = el.split(",")
    add("REJECT", f"ORB 3 179 {k + 1} {el} {dm}")
    add("REJECT", f"ORB 3 179 {k - 1} {','.join(els[:-1])} {dm}")
    flip = list(els)
    flip[3] = str(-int(flip[3]))
    add("REJECT", f"ORB 3 179 {k} {','.join(flip)} {dm}")
    off = list(els)
    off[14] = str(int(off[14]) + 1)
    add("REJECT", f"ORB 3 179 {k} {','.join(off)} {dm}")
    add("REJECT", f"ORB 3 179 {k} {','.join(els[:-1])} {dm}")
    add("REJECT", f"ORB 3 179 {k} {el} {(dm + 1) % MOD}")
    add("REJECT", f"ORB 6 358 {k} {el} {dm}")            # not reduced
    add("REJECT", f"ORB 179 3 {k} {el} {dm}")            # c >= d
    add("REJECT", f"ORB 0 5 0 - 5")                     # c = 0
    add("REJECT", f"ORB 3 -179 {k} {el} {dm}")          # negative d
    ok2, k2, el2, dm2, *_ = orb_rec(2, 3)
    add("REJECT", f"ORB 2 3 {k2} {el2} {(dm2 + MOD - 1) % MOD}")
    add("REJECT", f"ORB 1 2 1 0 {dm2}")                 # 1/2 is already terminal: K=0
    # RUN mutations on the 14-step run of 3/179 (a_0 = 61)
    add("REJECT", "RUN 3 179 0 15 61")                  # too long
    add("REJECT", "RUN 3 179 0 13 61")                  # not maximal on the right
    add("REJECT", "RUN 3 179 1 13 61")                  # not maximal on the left; 61 does not divide a_1
    add("REJECT", "RUN 3 179 0 14 59")                  # 59 does not divide a_0
    add("REJECT", "RUN 3 179 0 14 1")                   # not prime
    add("REJECT", "RUN 3 179 14 1 2")                   # step 14 has e = 8
    add("REJECT", "RUN 3 179 15 1 2")                   # step 15 has e=-1 but reduction g=2
    add("REJECT", "RUN 3 179 3 11 47")                  # inside run, not maximal (47 | a_3)
    # SYL mutations
    add("REJECT", "SYL 1 2 1 2")                        # wrong value
    add("REJECT", "SYL 2 4 2 5 6")                      # not increasing
    add("REJECT", "SYL 2 3 3 5 6")                      # equal terms
    add("REJECT", "SYL 1 1 1 1")                        # a_k = 1
    add("REJECT", "SYL 1 3 2 4")                        # not lowest terms
    add("REJECT", "SYL 2 2 4 3 4")                      # used 1/a_k for tail
    a3, P3, Q3 = sylv[3]
    add("REJECT", f"SYL 3 {' '.join(map(str, a3))} {P3} {Q3 + 1}")  # off by one
    # malformed / unknown / fake counterexample claims
    add("REJECT", "ORB 3 179 x 1 1")
    add("REJECT", "FOO 1 2")
    add("REJECT", "CEX 3 179")                          # the 'Delta=p+1' start: terminates
    add("REJECT", "CEX 1 2")
    add("REJECT", "CEX 2 3")
    add("REJECT", "CEX 7 61")

    sys.stdout.write("# Erdos #243 verification data (generated by make_data.py)\n")
    sys.stdout.write("\n".join(out) + "\n")
    sys.stderr.write(f"positives={pos} negatives={neg}\n")


if __name__ == "__main__":
    main()
