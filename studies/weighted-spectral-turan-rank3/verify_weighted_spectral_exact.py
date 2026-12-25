"""Exact verifier for the weighted rank-3 spectral Turan witnesses. Integers and Fractions only;
stdout is deterministic. Run from this directory: python3 -I -B verify_weighted_spectral_exact.py

Reads the graph tables in ./data/. Certified here: every listed witness, the non-obtuse witness,
the tampers, and a bounded exact unweighted / blow-up gate. NOT certified here: the floating point
sweeps behind "no violation found for n <= 8", the completeness of the graph tables, and the
larger blow-up sweep.
"""
from fractions import Fraction
from itertools import product
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True

# omega, order, adjacency bit masks, integer vectors in Z^3, ratio num/den
WITNESSES = {
    'w3_n9_small': {'omega': 3, 'n': 9, 'adj': [120, 408, 480, 179, 331, 205, 309, 302, 214], 'X': [[27, -32, 6], [39, 15, -55], [37, -3, 21], [23, -9, -40], [27, -1, -49], [43, -26, 22], [42, -26, 24], [33, 23, -24], [35, 24, -37]], 'num': 194766224, 'den': 292146085},
    'w3_n9_sharp': {'omega': 3, 'n': 9, 'adj': [120, 408, 480, 179, 331, 205, 309, 302, 214], 'X': [[497, -578, 114], [702, 274, -1000], [669, -58, 378], [413, -157, -728], [489, -15, -894], [788, -465, 402], [759, -469, 430], [602, 412, -440], [637, 432, -667]], 'num': 21153253411616, 'den': 31727930590809},
    'w3_n9_nonobtuse_sharp': {'omega': 3, 'n': 9, 'adj': [120, 408, 480, 179, 331, 205, 309, 302, 214], 'X': [[339, 271, 429], [1000, -286, -536], [295, -73, 529], [840, -98, -481], [614, 42, -331], [415, 149, 694], [424, 147, 691], [805, -372, -401], [564, -354, -216]], 'num': 7036373351803, 'den': 10554494680733},
    'w3_n10_small': {'omega': 3, 'n': 10, 'adj': [124, 908, 619, 407, 489, 917, 917, 634, 634, 486], 'X': [[-1, 5, 6], [1, -4, 7], [-3, 1, 8], [-2, -1, 8], [5, 6, 3], [8, -1, 2], [2, 7, 4], [7, 4, 2], [5, -5, 5], [7, -4, 4]], 'num': 30027, 'den': 44911},
    'w3_n10_sharp': {'omega': 3, 'n': 10, 'adj': [124, 908, 619, 407, 489, 917, 917, 634, 634, 486], 'X': [[-167, 611, 788], [74, -526, 860], [-316, 141, 982], [-257, -137, 1000], [582, 796, 363], [989, -75, 252], [274, 853, 493], [867, 499, 216], [583, -602, 585], [845, -441, 442]], 'num': 6760457467824, 'den': 10084301791405},
    'w4_n13_small': {'omega': 4, 'n': 13, 'adj': [3934, 7541, 7835, 7541, 5103, 7898, 3643, 7988, 7835, 3573, 5103, 5103, 3518], 'X': [[-3, 5, -7], [4, 1, -8], [-1, 3, -9], [-4, 6, -5], [8, 2, -4], [2, 9, 2], [-2, 8, 0], [7, 5, 0], [8, 2, -4], [4, 8, 2], [-2, 4, -8], [1, 9, 2], [7, 1, -6]], 'num': 319948, 'den': 426517},
    'w4_n13_sharp': {'omega': 4, 'n': 13, 'adj': [3934, 7541, 7835, 7541, 5103, 7898, 3643, 7988, 7835, 3573, 5103, 5103, 3518], 'X': [[-371, 522, -784], [402, 94, -908], [-131, 291, -959], [-436, 690, -505], [907, 210, -461], [194, 947, 243], [-218, 920, 11], [809, 540, 34], [896, 217, -396], [425, 856, 268], [-265, 417, -921], [134, 1000, 187], [778, 147, -667]], 'num': 3596541599306, 'den': 4782870540603},
    'w4_n14_small': {'omega': 4, 'n': 14, 'adj': [15934, 11645, 8139, 13287, 14275, 8139, 15550, 12156, 15550, 11453, 5111, 13287, 11645, 7131], 'X': [[5, 1, -2], [5, 3, 1], [2, -1, 5], [4, -3, -3], [5, 3, 1], [3, -5, 0], [2, -4, 3], [3, -5, 0], [4, 2, 4], [4, -3, -3], [4, 2, 4], [2, -4, 3], [2, -1, 5], [5, 1, -2]], 'num': 28133, 'den': 37472},
    'w4_n14_sharp': {'omega': 4, 'n': 14, 'adj': [15934, 11645, 8139, 13287, 14275, 8139, 15550, 12156, 15550, 11453, 5111, 13287, 11645, 7131], 'X': [[1000, 163, -465], [957, 558, 123], [469, -257, 978], [817, -516, -556], [957, 558, 123], [546, -969, -81], [391, -853, 601], [546, -969, -81], [721, 371, 765], [817, -516, -556], [721, 371, 765], [391, -853, 601], [469, -257, 978], [1000, 163, -465]], 'num': 40844622793753, 'den': 54211560753646},
    'w5_n16_small': {'omega': 5, 'n': 16, 'adj': [61310, 63481, 63481, 32487, 48871, 63967, 8127, 61310, 48871, 63967, 63967, 63481, 61310, 8127, 40623, 24503], 'X': [[0, -1, -9], [7, 6, -3], [0, -1, -9], [0, 1, -8], [4, -6, -4], [8, -5, -1], [8, -5, -1], [7, 6, -3], [9, 1, 0], [7, 6, -3], [0, -1, -9], [8, -5, -1], [8, -5, -1], [0, -3, -8], [3, 6, -6], [7, 6, -2]], 'num': 268764, 'den': 335809},
    'w5_n16_sharp': {'omega': 5, 'n': 16, 'adj': [61310, 63481, 63481, 32487, 48871, 63967, 8127, 61310, 48871, 63967, 63967, 63481, 61310, 8127, 40623, 24503], 'X': [[-9, -138, -1000], [734, 676, -304], [-9, -138, -1000], [-54, 134, -928], [440, -697, -442], [856, -581, -132], [857, -522, -89], [734, 676, -304], [988, 95, -12], [734, 676, -304], [-9, -138, -1000], [856, -581, -132], [856, -581, -132], [-3, -384, -857], [311, 625, -623], [744, 632, -247]], 'num': 37689169582086, 'den': 47050731899815},
    'w6_n22_small': {'omega': 6, 'n': 22, 'adj': [1965046, 3661789, 2030587, 3997686, 4177071, 3661789, 4189615, 4173439, 4177519, 4189615, 2096122, 2848767, 4189503, 3661789, 4177519, 2848767, 3997683, 3997686, 2848767, 3661789, 2848767, 2096122], 'X': [[3, 3, -8], [-3, 9, 3], [-3, 5, -8], [2, 8, 4], [-3, 5, -8], [-3, 5, -8], [-3, 9, 2], [-6, 7, -3], [8, 4, -4], [7, 6, 1], [-3, 9, 2], [8, 5, -3], [3, 3, -8], [5, 5, 1], [2, 8, 4], [-3, 5, -8], [8, 4, -4], [-6, 7, -3], [-3, 7, 2], [6, 4, -4], [1, 6, 3], [7, 6, 1]], 'num': 541212, 'den': 649279},
    'w6_n22_sharp': {'omega': 6, 'n': 22, 'adj': [1965046, 3661789, 2030587, 3997686, 4177071, 3661789, 4189615, 4173439, 4177519, 4189615, 2096122, 2848767, 4189503, 3661789, 4177519, 2848767, 3997683, 3997686, 2848767, 3661789, 2848767, 2096122], 'X': [[335, 367, -923], [-293, 1000, 306], [-311, 505, -886], [214, 910, 462], [-311, 505, -886], [-303, 521, -910], [-385, 951, 257], [-622, 762, -361], [841, 446, -462], [785, 675, 127], [-385, 951, 257], [876, 518, -379], [335, 367, -923], [565, 503, 94], [214, 910, 462], [-324, 530, -898], [841, 446, -462], [-622, 762, -361], [-329, 827, 213], [721, 394, -403], [165, 668, 329], [785, 675, 127]], 'num': 160532286465298, 'den': 192299638823703},
}


def need(ok, msg):
    if ok is not True:
        raise SystemExit("FAIL " + msg)


def has_clique(adj, k, cand=None):
    if k == 0:
        return True
    cand = (1 << len(adj)) - 1 if cand is None else cand
    while cand:
        v = cand.bit_length() - 1
        cand &= ~(1 << v)
        if has_clique(adj, k - 1, cand & adj[v]):
            return True
    return False


def replay(w):
    """Return (accepted, ratio, least Gram entry). Rebuilt from scratch, no bridge code."""
    adj, X, om = w["adj"], w["X"], w["omega"]
    n = len(adj)
    if n != w["n"] or len(X) != n or any(len(x) != 3 for x in X):
        return False, None, None
    if any(type(c) is not int for x in X for c in x):
        return False, None, None
    if any(adj[i] >> i & 1 or adj[i] >> n for i in range(n)):
        return False, None, None
    if any((adj[i] >> j ^ adj[j] >> i) & 1 for i in range(n) for j in range(n)) or has_clique(adj, om + 1):
        return False, None, None
    S = [[sum(a * b for a, b in zip(u, v)) for v in X] for u in X]
    A = [[S[i][j] if adj[i] >> j & 1 and S[i][j] > 0 else 0 for j in range(n)] for i in range(n)]
    R = range(n)
    inner = sum(A[i][j] * S[i][j] for i in R for j in R)
    a2 = sum(A[i][j] ** 2 for i in R for j in R)
    s2 = sum(S[i][j] ** 2 for i in R for j in R)
    r = Fraction(inner * inner, s2 * a2)
    ok = r == Fraction(w["num"], w["den"]) and om * inner * inner > (om - 1) * s2 * a2
    return ok, r, min(map(min, S))


def colourable(adj, k):
    n, c = len(adj), [0] * len(adj)

    def go(i, used):
        if i == n:
            return True
        for q in range(min(k, used + 1)):
            if all(c[j] != q for j in range(i) if adj[i] >> j & 1):
                c[i] = q
                if go(i + 1, max(used, q + 1)):
                    return True
        return False

    return go(0, 0)


def charpoly(B):
    """Integer characteristic polynomial, highest degree first (Faddeev-LeVerrier)."""
    n, R = len(B), range(len(B))
    M, c = [[int(i == j) for j in R] for i in R], [1]
    for k in range(1, n + 1):
        BM = [[sum(B[i][t] * M[t][j] for t in R if B[i][t]) for j in R] for i in R]
        q = -sum(BM[i][i] for i in R) // k
        c.append(q)
        M = [[BM[i][j] + (q if i == j else 0) for j in R] for i in R]
    return c


def roots_above(c, t):
    """Roots > t of a real-rooted polynomial: Descartes' rule is exact after shifting."""
    a, n = list(c), len(c) - 1
    for i in range(n):
        for j in range(1, n + 1 - i):
            a[j] += t * a[j - 1]
    s = [v > 0 for v in a if v]
    return sum(x != y for x, y in zip(s, s[1:]))


def below_two_thirds(adj, m):
    """Exact proof that the blow-up of adj with class sizes m has top-3 ratio < 2/3."""
    n = len(adj)
    B = [[m[j] if adj[i] >> j & 1 else 0 for j in range(n)] for i in range(n)]
    norm = sum(m[i] * B[i][j] for i in range(n) for j in range(n))
    c, top = charpoly(B), sum(m) + 1
    for bits in (4, 8, 14, 20):
        sc = [v << bits * k for k, v in enumerate(c)]
        tot = 0
        for r in range(3):
            lo, hi = 0, top << bits
            while hi - lo > 1:
                mid = (lo + hi) // 2
                if roots_above(sc, mid) > r:
                    lo = mid
                else:
                    hi = mid
            tot += hi * hi
        if 3 * tot < 2 * norm << 2 * bits:
            return True
    return False


def table(name):
    with open(os.path.join(HERE, "data", name), encoding="ascii") as f:
        for line in f:
            z = list(map(int, line.split()))
            yield z[1], z[2:]


def main():
    print("[1] exact weighted witnesses, all in Z^3")
    for k, w in WITNESSES.items():
        ok, r, least = replay(w)
        need(ok, k)
        print(f"  {k}: n={w['n']} omega={w['omega']} ratio={r} > {w['omega'] - 1}/{w['omega']} minGram={least}")
        if k == "w3_n9_nonobtuse_sharp":
            need(least >= 0, "non-obtuse sign")

    print("[2] tampers rejected")
    base = WITNESSES["w3_n9_small"]
    n, adj = base["n"], base["adj"]
    i, j = next((i, j) for i, j in product(range(n), repeat=2) if i < j and not adj[i] >> j & 1
                and has_clique([a | (1 << j if v == i else 1 << i if v == j else 0) for v, a in enumerate(adj)], 4))
    a4 = [a | (1 << j if v == i else 1 << i if v == j else 0) for v, a in enumerate(adj)]
    X2 = [list(x) for x in base["X"]]
    X2[0][0] += 1
    for name, d in (("clique-creating edge", dict(adj=a4)), ("changed coordinate", dict(X=X2)),
                    ("wrong numerator", dict(num=base["num"] + 1)), ("float coordinate", dict(X=[[1.0, 0, 0]] * n)),
                    ("asymmetric mask", dict(adj=[adj[0] ^ 2] + adj[1:])), ("omega lowered", dict(omega=2))):
        need(not replay({**base, **d})[0], "tamper accepted: " + name)
        print("  rejected:", name)

    print("[3] exact unweighted and blow-up gate, omega=3, graphs with chromatic number > 3")
    print("  (3-colourable graphs satisfy the bound by the pinching lemma)")
    cnt = 0
    for k in range(4, 9):
        gs = [a for _, a in table(f"all_w3_n{k}.txt") if not colourable(a, 3)]
        for a in gs:
            need(not has_clique(a, 4) and below_two_thirds(a, [1] * k), f"unweighted {a}")
        cnt += len(gs)
        print(f"  n={k}: {len(gs)} graphs, all strictly below 2/3")
    for fn in ("max_w3_n9.txt", "max_w3_n10.txt"):
        gs = [a for mx, a in table(fn) if mx and not colourable(a, 3)]
        for a in gs:
            need(not has_clique(a, 4) and below_two_thirds(a, [1] * len(a)), f"unweighted {a}")
        print(f"  {fn}: {len(gs)} maximal graphs, all strictly below 2/3")
    blow = 0
    for k in range(6, 9):
        for mx, a in table(f"all_w3_n{k}.txt"):
            if mx and not colourable(a, 3):
                for m in product((1, 3), repeat=k):
                    need(below_two_thirds(a, m), f"blow-up {a} {m}")
                    blow += 1
    print(f"  blow-ups with class sizes in {{1,3}} of maximal graphs, n<=8: {blow}, all strictly below 2/3")
    c7 = [66, 5, 10, 20, 40, 80, 33]
    c = charpoly([[c7[i] >> j & 1 for j in range(7)] for i in range(7)])
    # lambda_1 = 2 is a root, and two more roots exceed 31/25: 4 + 2(31/25)^2 > 7 = |A|^2 / 2
    sc = [v * 25**e for e, v in enumerate(c)]
    need(sum(v * 2 ** (7 - e) for e, v in enumerate(c)) == 0 and roots_above(sc, 31) == 3
         and 2 * (50**2 + 2 * 31**2) > 14 * 625, "C7 control")
    print("  positive control: C7 at omega=2 with three eigenvalues exceeds 1/2, detected exactly")

    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
