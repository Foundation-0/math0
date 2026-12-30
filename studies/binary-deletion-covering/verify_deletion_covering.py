#!/usr/bin/env python3
"""Exact zero-float verifier for the binary single-deletion covering strike.

Stdlib only (int, fractions.Fraction, hashlib, json).  ZERO floats, ZERO bare
asserts (every check goes through require(), which raises RuntimeError).
Deterministic stdout (sorted iteration, no timing) so that the three R4 modes
    python3 -I -B   /   python3 -I -O -B   /   python3 -I -B -W error
produce byte-identical output (checked externally via SHA-256).

Sections
  A  small-n cyclic witnesses: exhaustive coverage of all 2^(n-1) targets,
     exact ratio n*p/2^n, and independent brute-force minimality for n<=6.
  B  construction lemmas at concrete finite n (product cover, runs-mod-3
     balanced cover, Varshamov-Tenengolts perfect non-cyclic cover).
  C  obstruction lemmas, exhaustively certified at finite n (local-statistic
     modulus bound, balance multiset characterization, VT shift-syndrome
     log-threading tax).
  D  tampered negative controls that MUST fail.

No claim of an improved asymptotic upper bound is made here; see the report
for the honest N0/N1/N2 status of each statement.
"""
import hashlib
import json
from fractions import Fraction

# ----------------------------------------------------------------------------
# discipline helpers
# ----------------------------------------------------------------------------
_CHECKS = 0


def require(cond, msg):
    global _CHECKS
    _CHECKS += 1
    if not cond:
        raise RuntimeError("VERIFY FAIL: " + msg)


def bits(x, n):
    return [(x >> (n - 1 - i)) & 1 for i in range(n)]


# ----------------------------------------------------------------------------
# exact combinatorial primitives
# ----------------------------------------------------------------------------
def deletions(x, n):
    """frozenset of (n-1)-bit ints from deleting one position of n-bit x."""
    out = set()
    b = bits(x, n)
    for d in range(n):
        y = 0
        for i in range(n):
            if i != d:
                y = (y << 1) | b[i]
        out.add(y)
    return frozenset(out)


def insertion_ball(y, n):
    """frozenset of n-bit supersequences of (n-1)-bit y; |.| = n+1."""
    out = set()
    b = bits(y, n - 1)
    for p in range(n + 1):
        for v in (0, 1):
            seq = b[:p] + [v] + b[p:]
            x = 0
            for t in seq:
                x = (x << 1) | t
            out.add(x)
    return frozenset(out)


def word_windows(w, n):
    p = len(w)
    ws = []
    for a in range(p):
        x = 0
        for t in range(n):
            x = (x << 1) | w[(a + t) % p]
        ws.append(x)
    return ws


def covered_targets(w, n):
    seen = set()
    for x in word_windows(w, n):
        seen |= deletions(x, n)
    return seen


def covers(w, n):
    return len(covered_targets(w, n)) == (1 << (n - 1))


def vt(x, n, mod=None):
    if mod is None:
        mod = n + 1
    return sum((i + 1) * b for i, b in enumerate(bits(x, n))) % mod


def runs(x, n):
    b = bits(x, n)
    return 1 + sum(1 for i in range(n - 1) if b[i] != b[i + 1])


def weight(x, n):
    return sum(bits(x, n))


def balance_defect(S, n):
    indeg = {}
    outdeg = {}
    mask = (1 << (n - 1)) - 1
    for x in S:
        u = x >> 1
        v = x & mask
        outdeg[u] = outdeg.get(u, 0) + 1
        indeg[v] = indeg.get(v, 0) + 1
    verts = set(indeg) | set(outdeg)
    return sum(abs(indeg.get(v, 0) - outdeg.get(v, 0)) for v in verts)


def parse(s):
    return [int(c) for c in s]


# ----------------------------------------------------------------------------
# Section A: small-n witnesses
# ----------------------------------------------------------------------------
# Exact minimal periods M(n) for n=2..7.  Minimality is established by two
# independent methods, and the split is stated explicitly:
#   * n = 2..6 : re-proved EXHAUSTIVELY in Python below (brute_min_period
#     enumerates every cyclic word with w[0]=0 up to the claimed period).
#   * n = 7    : minimality proved by the C forward-checking searcher
#     search/exact_mn_fc.c (Python brute force at n=7 is infeasible, ~2^24
#     cyclic words); Python here re-verifies only that the p=24 witness covers.
WITNESS = {
    2: "01",
    3: "01",
    4: "001011",
    5: "0001101101",
    6: "0001010111011001",
    7: "000100010110010101111011",
}
M_EXACT = {2: 2, 3: 2, 4: 6, 5: 10, 6: 16, 7: 24}
# n for which Python independently re-proves minimality by brute force.
PYTHON_BRUTE_MIN_UPTO = 6

# n=8 is a BRACKET, not an exact value (a real verified witness, no stand-in):
#   lower bound M(8) >= 35 : exhaustive forward-checking search
#       (search/exact_mn_fc.c; `./exact_mn_fc 8 2 34` proves no covering word
#       exists for any period p <= 34).
#   upper bound M(8) <= 44 : the explicit cyclic witness below; its coverage of
#       all 128 targets is re-verified exhaustively in Python in section A.
N8_WITNESS = "01101000011110111000100001010101011110100110"
N8_UPPER = 44
N8_LOWER = 35


def brute_min_period(n, pmax):
    """Independent Python brute force: smallest p<=pmax with a covering word.
    Enumerates cyclic words with w[0]=0 (rotation symmetry)."""
    T = 1 << (n - 1)
    D = [deletions(x, n) for x in range(1 << n)]
    for p in range(1, pmax + 1):
        # enumerate w[1..p-1]; w[0]=0
        for tail in range(1 << (p - 1)):
            w = [0] + [(tail >> (p - 2 - i)) & 1 for i in range(p - 1)]
            seen = set()
            for a in range(p):
                x = 0
                for t in range(n):
                    x = (x << 1) | w[(a + t) % p]
                seen |= D[x]
                if len(seen) == T:
                    break
            if len(seen) == T:
                return p
    return None


def section_A():
    print("== A: small-n cyclic witnesses (exhaustive coverage) ==")
    rows = []
    # exact values n=2..7
    for n in sorted(WITNESS):
        w = parse(WITNESS[n])
        p = len(w)
        ok = covers(w, n)
        require(ok, f"n={n} witness does not cover")
        require(p == M_EXACT[n], f"n={n} witness period {p} != claimed M {M_EXACT[n]}")
        r = Fraction(n * p, 1 << n)
        rows.append((n, p, r))
        print(f"A n={n} M={p} word={WITNESS[n]} covers=True ratio={r}")
    # independent Python brute-force minimality for n=2..6 (exhaustive)
    for n in range(2, PYTHON_BRUTE_MIN_UPTO + 1):
        mp = brute_min_period(n, M_EXACT[n])
        require(mp == M_EXACT[n], f"n={n} Python brute min {mp} != {M_EXACT[n]}")
        print(f"A n={n} independent_python_bruteforce_minimality={mp}")
    # n=7 minimality is from the C searcher; Python re-verifies coverage only
    require(covers(parse(WITNESS[7]), 7), "n=7 witness coverage")
    print(f"A n=7 minimality=exact_mn_fc(C) coverage_reverified_python=True M={M_EXACT[7]}")
    # n=8 bracket: verify the upper-bound witness covers all 128 targets
    w8 = parse(N8_WITNESS)
    require(len(w8) == N8_UPPER, f"n=8 witness period {len(w8)} != {N8_UPPER}")
    require(covers(w8, 8), "n=8 upper-bound witness does not cover all 128 targets")
    r8 = Fraction(8 * N8_UPPER, 1 << 8)
    print(f"A n=8 UPPER_BOUND M(8)<={N8_UPPER} word={N8_WITNESS} covers=True ratio={r8}")
    print(f"A n=8 LOWER_BOUND M(8)>={N8_LOWER} (exhaustive exact_mn_fc, p<=34 none)")
    print(f"A n=8 BRACKET {N8_LOWER}<=M(8)<={N8_UPPER} (not claimed exact)")
    return rows


# ----------------------------------------------------------------------------
# Section B: construction lemmas (finite instances)
# ----------------------------------------------------------------------------
def product_cover(a, L):
    n = a + L
    A = [x for x in range(1 << a) if vt(x, a) == 0]
    S = set()
    for u in A:
        for v in range(1 << L):
            S.add((u << L) | v)
    return n, S


def section_B():
    print("== B: construction lemmas at finite n ==")
    # B1 product cover S = VT_0(a) x {0,1}^L covers all targets
    for (a, L) in [(2, 2), (3, 2), (3, 3), (4, 3), (5, 2), (4, 4)]:
        n, S = product_cover(a, L)
        seen = set()
        for x in S:
            seen |= deletions(x, n)
        require(len(seen) == (1 << (n - 1)), f"product cover a={a} L={L} fails")
        dens = Fraction(len(S), 1 << n)
        print(f"B1 product a={a} L={L} n={n} |S|={len(S)} covers=True density={dens}")
    # B2 runs-mod-3 balanced cover
    for n in [5, 6, 7, 8]:
        S = {x for x in range(1 << n) if runs(x, n) % 3 == 0}
        bd = balance_defect(S, n)
        require(bd == 0, f"runs-mod-3 n={n} not balanced (defect {bd})")
        seen = set()
        for x in S:
            seen |= deletions(x, n)
        T = 1 << (n - 1)
        missing = sorted(set(range(T)) - seen)
        # only the two alternating targets may be missing, and only when n%3==2
        alt = []
        for start in (0, 1):
            y = 0
            for i in range(n - 1):
                y = (y << 1) | ((start + i) & 1)
            alt.append(y)
        require(set(missing) <= set(alt), f"runs-mod-3 n={n} misses non-alternating {missing}")
        if n % 3 == 2:
            require(set(missing) == set(alt), f"runs-mod-3 n={n} expected both alternating missing")
        else:
            require(not missing, f"runs-mod-3 n={n} should cover all")
        dens = Fraction(len(S), 1 << n)
        print(f"B2 runs_mod3 n={n} |S|={len(S)} balanced=True missing={missing} density={dens}")
    # B3 VT perfect non-cyclic cover: each y has exactly one VT_0 supersequence
    for n in [4, 5, 6, 7]:
        VT0 = {x for x in range(1 << n) if vt(x, n) == 0}
        for y in range(1 << (n - 1)):
            ball = insertion_ball(y, n)
            require(len(ball) == n + 1, f"|I_1| != n+1 at n={n} y={y}")
            hits = ball & VT0
            require(len(hits) == 1, f"VT_0 not perfect at n={n} y={y}: {len(hits)}")
        print(f"B3 VT_perfect n={n} |VT0|={len(VT0)} ball_size={n+1} unique_hit=True")


# ----------------------------------------------------------------------------
# Section C: obstruction lemmas (finite exhaustive certification)
# ----------------------------------------------------------------------------
def section_C():
    print("== C: obstruction lemmas (finite exhaustive) ==")
    # C1 local-statistic ball image spans <=3 consecutive values
    for n in [5, 6, 7, 8]:
        for y in range(1 << (n - 1)):
            ball = insertion_ball(y, n)
            wvals = {weight(x, n) for x in ball}
            rvals = {runs(x, n) for x in ball}
            require(max(wvals) - min(wvals) <= 1, f"weight ball span>1 n={n} y={y}")
            require(len(wvals) <= 2, f"weight ball >2 values n={n} y={y}")
            require(max(rvals) - min(rvals) <= 2, f"runs ball span>2 n={n} y={y}")
            require(len(rvals) <= 3, f"runs ball >3 values n={n} y={y}")
        print(f"C1 local_stat_ball_span n={n} weight<=2vals runs<=3vals certified")
    # C1b modulus>=4 local congruence fails to cover (exhibit uncovered y)
    for n in [6, 7, 8]:
        for tname, tf in [("weight", weight), ("runs", runs)]:
            for m in [4, 5]:
                S = {x for x in range(1 << n) if tf(x, n) % m == 0}
                seen = set()
                for x in S:
                    seen |= deletions(x, n)
                miss = sorted(set(range(1 << (n - 1))) - seen)
                require(miss, f"{tname}-mod-{m} n={n} unexpectedly covers all")
                print(f"C1b {tname}_mod{m} n={n} uncovered_count={len(miss)} witness_y={miss[0]}")
    # C2 balance multiset characterization
    for n in [5, 6, 7]:
        mask = (1 << (n - 1)) - 1
        for v in range(1 << (n - 1)):
            for tname, tf in [("weight", weight), ("runs", runs)]:
                in_ms = sorted([tf((0 << (n - 1)) | v, n), tf((1 << (n - 1)) | v, n)])
                out_ms = sorted([tf((v << 1) | 0, n), tf((v << 1) | 1, n)])
                require(in_ms == out_ms, f"balance multiset fails {tname} n={n} v={v}")
        # VT syndrome multiset fails for some v
        bad = None
        for v in range(1 << (n - 1)):
            in_ms = sorted([vt((0 << (n - 1)) | v, n), vt((1 << (n - 1)) | v, n)])
            out_ms = sorted([vt((v << 1) | 0, n), vt((v << 1) | 1, n)])
            if in_ms != out_ms:
                bad = v
                break
        require(bad is not None, f"VT balance multiset should fail n={n}")
        print(f"C2 balance_multiset n={n} weight/runs=OK VT_fails_at_v={bad}")
    # C3 VT shift-syndrome formula + log-threading tax
    for n in [5, 6, 7]:
        mod = n + 1
        # formula: sigma(shift-left-by-s of x appended with b-string) exact check
        for x in range(1 << n):
            for s in range(1, 4):
                for bb in range(1 << s):
                    bx = bits(x, n)
                    appended = [(bb >> (s - 1 - j)) & 1 for j in range(s)]
                    xp = bx[s:] + appended
                    xx = 0
                    for t in xp:
                        xx = (xx << 1) | t
                    # sigma(x') = sigma(x) - sum_{i< s}(i+1)x_i - s*(wt(x)-sum_{i<s}x_i)
                    #             + sum_{j}(n-s+j+1)*b_j   (all mod mod)
                    head = sum((i + 1) * bx[i] for i in range(s))
                    wtx = sum(bx)
                    tail = sum((n - s + j + 1) * appended[j] for j in range(s))
                    pred = (vt(x, n, mod) - head - s * (wtx - sum(bx[:s])) + tail) % mod
                    require(pred == vt(xx, n, mod), f"shift-syndrome formula n={n} x={x} s={s}")
        # log-tax: for s < ceil(log2(n+1)), some VT_0 word has no s-shift successor in VT_0
        VT0 = {x for x in range(1 << n) if vt(x, n) == 0}
        s = 1
        while (1 << s) < mod:
            stuck = None
            for x in sorted(VT0):
                bx = bits(x, n)
                ok = False
                for bb in range(1 << s):
                    appended = [(bb >> (s - 1 - j)) & 1 for j in range(s)]
                    xp = bx[s:] + appended
                    xx = 0
                    for t in xp:
                        xx = (xx << 1) | t
                    if xx in VT0:
                        ok = True
                        break
                if not ok:
                    stuck = x
                    break
            require(stuck is not None, f"log-tax: s={s} n={n} all VT0 have successor (unexpected)")
            print(f"C3 log_tax n={n} s={s} 2^s={1<<s}<n+1={mod} stuck_VT0_word={stuck}")
            s += 1


# ----------------------------------------------------------------------------
# Section D: tampered negative controls (must fail)
# ----------------------------------------------------------------------------
def expect_fail(fn, label):
    global _CHECKS
    try:
        fn()
    except RuntimeError:
        _CHECKS += 1
        print(f"D negative_control {label} correctly_rejected")
        return
    raise RuntimeError("negative control NOT rejected: " + label)


def section_D():
    print("== D: tampered negative controls ==")
    # a non-covering word claimed to cover
    expect_fail(lambda: require(covers(parse("000111"), 4), "tampered n=4 word"),
                "noncovering_word_n4")
    # VT_0 claimed balanced
    expect_fail(lambda: require(balance_defect({x for x in range(1 << 6) if vt(x, 6) == 0}, 6) == 0,
                                "tampered VT0 balanced"),
                "VT0_not_balanced_n6")
    # runs-mod-4 claimed to cover all
    expect_fail(lambda: require(
        len(set().union(*[deletions(x, 7) for x in range(1 << 7) if runs(x, 7) % 4 == 0])) == (1 << 6),
        "tampered runs-mod-4 cover"), "runs_mod4_not_cover_n7")
    # wrong insertion ball size claim
    expect_fail(lambda: require(len(insertion_ball(0, 5)) == 5, "tampered ball size"),
                "ball_size_not_n_plus_1")
    # wrong period claim
    expect_fail(lambda: require(len(parse(WITNESS[5])) == 9, "tampered M5"), "wrong_M5_period")
    # tampered n=8 witness (one bit flipped) must NOT cover all 128 targets
    def _tampered_n8():
        w = parse(N8_WITNESS)
        w[0] ^= 1
        require(covers(w, 8), "tampered n=8 word unexpectedly covers")
    expect_fail(_tampered_n8, "tampered_n8_witness")
    # a period below the n=8 lower bound cannot cover: spot-check p=N8_LOWER-1
    # is infeasible to exhaust here, so instead assert the bracket is consistent
    expect_fail(lambda: require(N8_LOWER > N8_UPPER, "inconsistent n=8 bracket"),
                "n8_bracket_inconsistent")


def main():
    rows = section_A()
    section_B()
    section_C()
    section_D()
    summary = {
        "M_exact": {str(n): M_EXACT[n] for n in sorted(M_EXACT)},
        "M8_bracket": [N8_LOWER, N8_UPPER],
        "ratios": {str(n): str(r) for (n, p, r) in rows},
        "checks": _CHECKS,
        "status": "ALL_CHECKS_PASS",
    }
    js = json.dumps(summary, sort_keys=True)
    print("SUMMARY_JSON " + js)
    print("SUMMARY_SHA256 " + hashlib.sha256(js.encode()).hexdigest())
    print(f"TOTAL_CHECKS {_CHECKS}")
    print("RESULT PASS")


if __name__ == "__main__":
    main()