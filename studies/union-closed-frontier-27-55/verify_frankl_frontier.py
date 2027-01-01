#!/usr/bin/env python3
"""Exact verifier: sharp local abundance constants c(L). int/Fraction only."""
from fractions import Fraction as Fr

CHECKS = 0
def need(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise RuntimeError("CHECK FAILED: " + msg)

def scan(L, n, w, c):
    """Enumerate every nonempty union-closed G in 2^[n] with G+L in G, and evaluate
    sum_{A in G} (w(A) - c). Returns (count, minimum, families attaining 0)."""
    N = 1 << n
    val = [sum(w[i] for i in range(n) if A >> i & 1) - c for A in range(N)]
    st = [0, None]; tight = []
    def rec(m, G, mem, s):
        if m < 0:
            if G:
                st[0] += 1
                if st[1] is None or s < st[1]: st[1] = s
                if s == 0: tight.append(G)
            return
        rec(m - 1, G, mem, s)
        for g in mem:
            if not G >> (m | g) & 1: return
        for l in L:
            if (m | l) != m and not G >> (m | l) & 1: return
        rec(m - 1, G | 1 << m, mem + [m], s + val[m])
    rec(N - 1, 0, [], 0)
    return st[0], st[1], sorted(tight)

def members(G, n): return [A for A in range(1 << n) if G >> A & 1]
def freq(ms, i): return sum(A >> i & 1 for A in ms)
def closed(ms):
    s = set(ms)
    return all((a | b) in s for a in ms for b in ms)

# name, L, n, weights w, constant c, claimed value c/sum(w), one period of fibres
G1 = [0, 1, 2, 3, 7, 8, 9, 10, 11, 15]
G1s = [0, 1, 2, 3, 4, 5, 6, 7, 11, 15]
G2 = [0, 4, 7, 8, 11, 12, 15]
H1 = [0, 1, 6, 7, 25, 31]
H1s = [0, 1, 24, 25, 7, 31]
H2 = [2 * a for a in range(16)] + [7, 15, 23, 25, 27, 29, 31]
CASES = [
 ("{123}", [7], 3, [1, 1, 1], Fr(4, 3), Fr(4, 9), [[0, 1, 7], [0, 2, 7], [0, 4, 7]]),
 ("{1234}", [15], 4, [1] * 4, Fr(8, 5), Fr(2, 5),
  [[0, 1, 2, 3, 15], [0, 4, 8, 12, 15]]),
 ("{123,124}", [7, 11], 4, [31, 31, 24, 24], 54, Fr(27, 55), [G1, G1s] + [G2] * 5),
 ("{123,145}", [7, 25], 5, [41, 25, 25, 25, 25], 69, Fr(23, 47), [H1, H1, H1s, H1s, H2]),
]

def build(L, n, period, m):
    """Exterior U has q=len(period)*m points; fibre over U-{j} is period[j mod p];
    full cube over U; union-closure of L with the empty set over the empty trace."""
    q = len(period) * m; U = (1 << q) - 1; F = set()
    for j in range(q):
        for A in period[j % len(period)]: F.add(A | (U ^ (1 << j)) << n)
    for A in range(1 << n): F.add(A | U << n)
    bot = {0} | set(L)
    while True:
        new = {a | b for a in bot for b in bot} - bot
        if not new: break
        bot |= new
    return F | bot, len(bot)

def check_case(case, ms=(1, 2, 3)):
    name, L, n, w, c, value, period = case
    need(all(x >= 0 for x in w) and sum(w) > 0, "weights")
    need(Fr(c) / sum(w) == value, name + " value = c/|w|")
    k, mn, tight = scan(L, n, w, c)
    need(mn >= 0, name + " local inequality")
    # period: each fibre admissible and tight, coordinate frequencies all equal value
    tot = sum(len(P) for P in period)
    for P in period:
        need(len(set(P)) == len(P) and closed(P), name + " fibre union-closed")
        need(all((a | l) in P for a in P for l in L), name + " fibre L-closed")
        need(sum(1 << a for a in P) in tight, name + " fibre tight")
    for i in range(n):
        need(Fr(sum(freq(P, i) for P in period), tot) == value, name + " period balanced")
    # explicit global families
    rows = []
    for m in ms:
        F, b = build(L, n, period, m); F = sorted(F)
        need(closed(F), name + " global union-closed")
        need(all(l in F for l in L), name + " L in F")
        need(len(F) == tot * m + (1 << n) + b, name + " size formula")
        mx = max(freq(F, i) for i in range(n))
        need(Fr(mx, len(F)) > value, name + " strictly above value")
        need(mx - value * tot * m <= (1 << (n - 1)) + b, name + " bounded excess")
        rows.append("%d/%d" % (mx, len(F)))
    # non-attainment: in an equality family all fibres are tight and lie in the tight top
    # fibre W (they all contain the empty set, so G_T is inside W), and the frequency vector is balanced. For every tight W some linear form
    # that vanishes on balanced vectors has one strict sign on all tight G inside W.
    if n <= 5:
        need(c > 0 and min(w) > 0 and all(G & 1 for G in tight), name + " tight fibres contain the empty set")
        for W in tight:
            sub = [members(G, n) for G in tight if G & ~W == 0]
            ok = False
            for i in range(n):
                for j in range(n):
                    if i != j and all(freq(G, i) > freq(G, j) for G in sub): ok = True
            need(ok, name + " equality impossible")
    print("%-10s c=%-6s closed families=%d min slack=%s tight=%d period=%d/%d families=%s"
          % (name, value, k, mn, len(tight), value * tot, tot, " ".join(rows)))
    return k

def main():
    counts = {c[0]: check_case(c) for c in CASES}
    # independent brute force over all 2^16 subsets for {123,124}
    cnt = 0; w = CASES[2][3]; bad = 0
    val = [sum(w[i] for i in range(4) if A >> i & 1) - 54 for A in range(16)]
    for G in range(1, 1 << 16):
        ms = members(G, 4); s = set(ms)
        if 15 not in s: continue
        if all((a | 7) in s and (a | 11) in s for a in ms) and closed(ms):
            cnt += 1; bad += sum(val[a] for a in ms) < 0
    need(cnt == counts["{123,124}"] and bad == 0, "brute force agreement")
    print("brute force 2^16: %d closed families, 0 violations" % cnt)
    # global lower bound on pseudo-random families with 5 exterior points
    x = 20261222; done = 0
    for name, L, n, _, _, value, _ in CASES:
        for _ in range(150):
            F = set(L) | {a | b for a in L for b in L}
            for _ in range(7):
                x = (x * 6364136223846793005 + 1442695040888963407) % 2**64
                g = (x >> 20) % (1 << (n + 5)); F |= {g | a for a in F} | {g}
            F = sorted(F)
            need(closed(F), "random family closed")
            need(max(freq(F, i) for i in range(n)) > value * len(F), "global bound " + name)
            done += 1
    print("random global families: %d" % done)
    # tamper tests: each corrupted input must be rejected
    c3 = CASES[2]; c4 = CASES[3]; c1 = CASES[0]
    def rep(case, **kw):
        k = ["name", "L", "n", "w", "c", "value", "period"]
        return tuple(kw.get(a, b) for a, b in zip(k, case))
    T = [
     ("constant 28/55", rep(c3, c=56, value=Fr(28, 55)), "local inequality"),
     ("constant raised by 1/1000", rep(c3, c=54 + Fr(1, 1000), value=(54 + Fr(1, 1000)) / 110), "local inequality"),
     ("uniform weights", rep(c3, w=[1] * 4, c=Fr(108, 55)), "local inequality"),
     ("weights 32,32,23,23", rep(c3, w=[32, 32, 23, 23]), "local inequality"),
     ("negative weight", rep(c3, w=[86, -24, 24, 24]), "weights"),
     ("value/weight mismatch", rep(c3, value=Fr(1, 2)), "value = c/|w|"),
     ("L reduced to {123}", rep(c3, L=[7]), "local inequality"),
     ("fibre missing 1234", rep(c3, period=[G1[:-1], G1s] + [G2] * 5), "fibre union-closed"),
     ("fibre with extra 1", rep(c3, period=[G1, G1s] + [G2] * 4 + [G2 + [1]]), "fibre union-closed"),
     ("fibre not L-closed", rep(c3, period=[[0, 1, 15]] + [G2] * 5), "fibre L-closed"),
     ("fibre admissible, not tight", rep(c3, period=[[0, 7, 11, 15]] + [G2] * 5), "fibre tight"),
     ("unbalanced period 2+4", rep(c3, period=[G1, G1s] + [G2] * 4), "period balanced"),
     ("unsymmetrised period", rep(c3, period=[G1, G1] + [G2] * 5), "period balanced"),
     ("{123} at 1/2", rep(c1, c=Fr(3, 2), value=Fr(1, 2)), "local inequality"),
     ("{123,145} at 1/2", rep(c4, c=Fr(141, 2), value=Fr(1, 2)), "local inequality"),
    ]
    import io, contextlib
    for label, case, where in T:
        hit = None
        try:
            with contextlib.redirect_stdout(io.StringIO()): check_case(case, (1,))
        except RuntimeError as e: hit = str(e)
        need(hit is not None and hit.endswith(where), "tamper not rejected as expected: %s (%s)" % (label, hit))
        print("tamper rejected: %s [%s]" % (label, where))
    print("tamper tests: %d" % len(T))
    print("checks: %d" % CHECKS)
    print("ALL PASS")

main()
