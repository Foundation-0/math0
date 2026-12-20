"""Claim 2 (circuits): exhaustive over all unordered triples in the box."""
import sys
from math import gcd
from fractions import Fraction
from itertools import combinations


def fail(msg):
    print("FAIL " + msg)
    sys.exit(1)


def best_c(m, n):
    pts = [(x, y) for x in range(-m, m + 1) for y in range(-n, n + 1) if (x, y) != (0, 0)]
    N = len(pts)
    det = [[pts[i][0] * pts[j][1] - pts[i][1] * pts[j][0] for j in range(N)] for i in range(N)]
    best = Fraction(0)
    wit = None
    cnt = 0
    for i in range(N):
        di = det[i]
        for j in range(i + 1, N):
            duv = abs(di[j])
            if duv == 0:
                continue
            dj = det[j]
            for k in range(j + 1, N):
                a = abs(di[k])
                b = abs(dj[k])
                if a == 0 or b == 0:
                    continue
                cnt += 1
                g = gcd(gcd(a, b), duv)
                v = Fraction(a + b + duv, g)
                if v > best:
                    best = v
                    wit = (pts[i], pts[j], pts[k])
    return best, wit, cnt


def delta(m, n, drop=None, bound=300):
    best = None
    for i in range(1, bound + 1):
        for j in range(1, bound + 1):
            if best is not None and i * j >= best:
                break
            if gcd(i, m) != 1 or gcd(j, n) != 1:
                continue
            if drop != "third" and gcd(2 * m - i, 2 * n - j) != 1:
                continue
            best = i * j
    if best is None or best > bound:
        fail("delta search bound too small")
    return best


CASES = [(m, n) for m in range(2, 6) for n in range(m, 7)]


def main():
    computed = {}
    total = 0
    for (m, n) in CASES:
        b, w, c = best_c(m, n)
        computed[(m, n)] = (b, w)
        total += c
        print("m=%d n=%d max c=%s witness=%s delta=%d 4mn-delta=%d triples=%d" %
              (m, n, b, w, delta(m, n), 4 * m * n - delta(m, n), c))
    print("cases run: %d of %d, valid triples examined: %d" % (len(CASES), len(CASES), total))

    def verify(formula):
        bad = []
        for (m, n) in CASES:
            if computed[(m, n)][0] != formula(m, n):
                bad.append((m, n, computed[(m, n)][0], formula(m, n)))
        return bad

    bad = verify(lambda m, n: 4 * m * n - delta(m, n))
    if bad:
        fail("claim mismatch (m,n,computed,formula): %s" % bad[:5])
    for (m, n, v) in [(2, 2, 13), (3, 3, 34), (5, 6, 119)]:
        if computed[(m, n)][0] != v:
            fail("expected value %d at (%d,%d) got %s" % (v, m, n, computed[(m, n)][0]))
    print("claim verified on all cases; expected values 13,34,119 confirmed")

    # controls
    if not verify(lambda m, n: 4 * m * n - delta(m, n) - 1):
        fail("control delta+1 not rejected")
    if not verify(lambda m, n: 4 * m * n - delta(m, n, drop="third")):
        fail("control (drop gcd(2m-i,2n-j) condition) not rejected")
    if not verify(lambda m, n: 4 * m * n - 3):
        fail("control constant delta=3 not rejected")
    print("controls (delta+1, drop third gcd condition, constant delta=3) rejected")
    print("PASS check_002_circuits")


main()
