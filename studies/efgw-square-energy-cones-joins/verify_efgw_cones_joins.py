"""Exact verifier for the proofs in README.md. int and Fraction only; no floating point."""
import random
from fractions import Fraction as F
from itertools import combinations, permutations, product

COUNT = {}


def check(ok, sec, msg):
    if not ok:
        raise RuntimeError("FAIL [" + sec + "] " + msg)
    COUNT[sec] = COUNT.get(sec, 0) + 1


# ---------- exact spectra ----------
def charpoly(A):
    n = len(A)
    nb = [[j for j in range(n) if A[i][j]] for i in range(n)]
    c = [0] * n + [1]
    M = [[0] * n for _ in range(n)]
    for k in range(1, n + 1):
        for i in range(n):
            M[i][i] += c[n - k + 1]
        M = [[sum(M[l][j] for l in nb[i]) for j in range(n)] for i in range(n)]
        t = sum(M[i][i] for i in range(n))
        if t % k:
            raise RuntimeError("Faddeev-LeVerrier division")
        c[n - k] = -t // k
    return c


def above(q, a):
    """Number of roots > a of a real-rooted polynomial (Descartes is exact there)."""
    q = q[:]
    n = len(q) - 1
    for i in range(n):
        for j in range(n - 1, i - 1, -1):
            q[j] += a * q[j + 1]
    s = [x > 0 for x in q if x]
    return sum(s[i] != s[i + 1] for i in range(len(s) - 1))


CACHE = {}


def sminus(A, bits=12):
    """Rational enclosure lo <= s^-(A) <= hi."""
    p = charpoly(A)
    key = (tuple(p), bits)
    if key not in CACHE:
        n, K = len(A), 1 << bits
        q = [(-1) ** i * p[i] * K ** (n - i) for i in range(n + 1)]
        lo = hi = 0
        for i in range(1, above(q, 0) + 1):
            a, b = 0, n * K
            while b - a > 1:
                m = (a + b) // 2
                if above(q, m) >= i:
                    a = m
                else:
                    b = m
            lo, hi = lo + a * a, hi + b * b
        CACHE[key] = (F(lo, K * K), F(hi, K * K))
    return CACHE[key]


# ---------- graphs ----------
def canon(A):
    n = len(A)
    d = [sum(r) for r in A]
    inv = [(d[i], tuple(sorted(d[j] for j in range(n) if A[i][j]))) for i in range(n)]
    cls = [[i for i in range(n) if inv[i] == v] for v in sorted(set(inv))]
    best = None
    for ps in product(*[list(permutations(c)) for c in cls]):
        o = [i for c in ps for i in c]
        t = tuple(A[o[i]][o[j]] for i in range(n) for j in range(i))
        if best is None or t < best:
            best = t
    return tuple(sorted(inv)), best


def all_graphs(N):
    out = {1: [[[0]]]}
    for k in range(2, N + 1):
        seen = {}
        for A in out[k - 1]:
            for m in range(1 << (k - 1)):
                r = [m >> i & 1 for i in range(k - 1)]
                B = [A[i] + [r[i]] for i in range(k - 1)] + [r + [0]]
                seen.setdefault(canon(B), B)
        out[k] = [seen[x] for x in sorted(seen)]
    return out


def join(A, B):
    a, b = len(A), len(B)
    return [r + [1] * b for r in A] + [[1] * a + r for r in B]


def comp(A):
    n = len(A)
    return [[int(i != j and not A[i][j]) for j in range(n)] for i in range(n)]


def sub(A, S):
    return [[A[i][j] for j in S] for i in S]


def drop(A, S):
    return sub(A, [i for i in range(len(A)) if i not in S])


def dominating(A):
    return any(sum(r) == len(A) - 1 for r in A)


def no_isolated(H):
    return all(any(r) for r in H)


def p3s(A):
    n = len(A)
    return [t for t in combinations(range(n), 3)
            if sum(A[i][j] for i, j in combinations(t, 2)) == 2]


def is_cograph(A):
    for t in combinations(range(len(A)), 4):
        if sorted(sum(A[i][j] for j in t) for i in t) == [1, 1, 2, 2]:
            return False
    return True


def star(m):
    return join([[0]], [[0] * m for _ in range(m)])


def complete(n):
    return comp([[0] * n for _ in range(n)])


# ---------- claims, written as functions so that tamper tests can call them ----------
def claim_join_bound(A, bound, sec, strict=False):
    lo, hi = sminus(A)
    check(lo > bound if strict else hi >= bound, sec, "s^- in [%s,%s], bound %s" % (lo, hi, bound))
    return lo


def claim_poly_positive(f, lo, hi, steps, sec):
    """f given by coefficients. Positivity on [lo,hi] by exact Taylor lower bounds on cells."""
    h = F(hi - lo) / steps / 2
    for k in range(steps):
        m = lo + (2 * k + 1) * h
        c, t = list(f), []
        while c:                                  # Taylor coefficients at m by synthetic division
            acc = F(0)
            for i in range(len(c) - 1, -1, -1):
                acc = acc * m + c[i]
                c[i] = acc
            t.append(c.pop(0))
        check(t[0] - sum(abs(x) * h ** (i + 1) for i, x in enumerate(t[1:])) > 0, sec, "cell %d" % k)


def psd(M):
    """Exact PSD test: all principal minors nonnegative."""
    def det(B):
        if not B:
            return 1
        return sum((-1) ** j * B[0][j] * det([r[:j] + r[j + 1:] for r in B[1:]]) for j in range(len(B)))
    return all(det(sub(M, S)) >= 0 for k in range(1, len(M) + 1) for S in combinations(range(len(M)), k))


def claim_p3(M, thr, sec):
    check(psd(M), sec, "test matrix is not PSD")
    X = [[int(abs(i - j) == 1) - M[i][j] for j in range(3)] for i in range(3)]
    cost = [X[i][i] ** 2 + 2 * sum(X[i][j] ** 2 for j in range(3) if j != i) for i in range(3)]
    check(max(cost) > thr, sec, "max deletion cost %s" % max(cost))


def block_cost(r, e, q, p, x, y):
    return e * e + 2 * r * q * q + r * p * p + r * (r - 1) * (1 - p) ** 2 + 4 * x * x + 4 * r * y * y


def claim_block(r, c, e, q, p, x, y, sec, thr=4, blocks=2):
    check(psd([[c, 1 - x, 1 - y], [1 - x, e, q], [1 - y, q, p]]), sec, "block is not PSD")
    check(block_cost(r, e, q, p, x, y) <= r + 1, sec, "budget")
    check(4 * c * c + blocks * (4 * x * x + 4 * r * y * y) > thr, sec, "pair cost too small")


def structure(H):
    """Trichotomy for a graph H (complement of a side) without isolated vertices."""
    n = len(H)
    N = [{j for j in range(n) if H[i][j]} for i in range(n)]
    leaves = {z for z in range(n) if len(N[z]) == 1}
    supp = {u for u in range(n) if N[u] & leaves}
    G = comp(H)
    for t in p3s(G):
        if not supp & set(t):
            check(all(no_isolated(drop(H, {u})) for u in t), "structure", "P3 deletion makes isolated vertex")
            return "P3"
    if is_cograph(G):
        return "cograph"
    D = {frozenset({u} | (N[u] & leaves)) for u in supp}
    check(len(D) >= 2, "structure", "fewer than two blocks")
    for a, b in combinations(D, 2):
        check(not a & b, "structure", "blocks overlap")
    for d in D:
        check(len(d) < n and no_isolated(drop(H, d)), "structure", "bad block")
        check(sum(map(sum, sub(H, sorted(d)))) == 2 * (len(d) - 1)
              and any(len(N[u] & d) == len(d) - 1 for u in d), "structure", "block is not a star")
    return "blocks"


def main():
    gs = all_graphs(6)
    check([len(gs[k]) for k in range(1, 7)] == [1, 2, 4, 11, 34, 156], "enumeration", "graph counts")

    # A. polynomial inequalities used in the proofs
    # 16(1-y)^4 - 6(1-4y^2)(1-2y^2) on [0,1/2]; for y<0 the term (1-y)^4 only grows
    claim_poly_positive([10, -64, 132, -64, -32], F(0), F(1, 2), 40, "polynomials")
    check(64 - 4 * F(23, 2) * F(3, 2) < 0, "polynomials", "disc 23/2 y^2 - 8y + 3/2")
    check(F(5, 2) ** 2 > 6 and F(17, 12) ** 2 > 2, "polynomials", "rational root bounds")
    check(16 - 4 * F(23, 6) * F(7, 6) < 0, "polynomials", "disc 23/6 b^2 - 4b + 7/6")
    check(F(13, 10) ** 4 + 2 > 4 and F(49, 100) > F(3, 8) * F(6, 5), "polynomials", "end case 1")
    check(F(113, 100) ** 4 + F(12, 5) > 4 and F(87, 100) ** 2 > F(3, 4), "polynomials", "end case 2")

    # B. local lemmas on exact rational PSD data
    rnd = random.Random(283)
    for _ in range(3000):
        B = [[F(rnd.randint(-8, 8), 9) for _ in range(3)] for _ in range(3)]
        claim_p3([[sum(x * y for x, y in zip(u, v)) for v in B] for u in B], 1, "P3 lemma samples")
    for a in range(20, 81, 4):                    # rank-one grid around the critical region
        for b in range(20, 101, 4):
            v = [F(a, 100), F(b, 100), F(a, 100)]
            claim_p3([[x * y for y in v] for x in v], 1, "P3 lemma samples")
    for r in (1, 2, 3, 4, 7, 20):
        for ie, iq, ih, ix, iy in product(range(0, 11, 2), range(0, 9, 2), range(-10, 5, 2),
                                          range(-2, 7, 2), range(-2, 7, 2)):
            e, q, x, y = F(ie, 8), F(iq, 8), F(ix, 10), F(iy, 10)
            p = 1 - (1 + F(ih, 8)) / r
            if p <= 0 or e * p < q * q or block_cost(r, e, q, p, x, y) > r + 1:
                continue
            det = e * p - q * q
            u, v = 1 - x, 1 - y
            if det > 0:
                c = (u * u * p - 2 * u * v * q + v * v * e) / det
            elif e > 0 and u * q == v * e:
                c = u * u / e
            else:
                continue
            claim_block(r, c, e, q, p, x, y, "heavy block grid")

    # C. structure lemma: every H without isolated vertices, orders 2..7 (order 7 with repeats)
    kinds = {}
    seven = ([A[i] + [m >> i & 1] for i in range(6)] + [[m >> i & 1 for i in range(6)] + [0]]
             for A in gs[6] for m in range(1, 64))
    for H in (H for part in (gs[2], gs[3], gs[4], gs[5], gs[6], seven) for H in part):
        if no_isolated(H):
            k = structure(H)
            check(True, "structure", "")
            kinds[k] = kinds.get(k, 0) + 1

    # D. all cones and joins of order <= 7, and joins without dominating vertex of order 8
    least = {}
    for n in range(2, 9):
        for a in range(1, n // 2 + 1):
            if n - a > 6:
                continue
            for i, A in enumerate(gs[a]):
                for j, B in enumerate(gs[n - a]):
                    if a == n - a and j < i:
                        continue
                    G = join(A, B)
                    dom, m2 = dominating(G), sum(map(sum, G))
                    if n == 8 and dom:
                        continue
                    if dom:
                        eq = m2 == n * (n - 1) or m2 == 2 * (n - 1)     # K_n or a star
                        claim_join_bound(G, n - 1, "joins, dominating vertex", strict=not eq)
                    else:
                        c4 = n == 4                                    # 2K1 v 2K1 = C4
                        lo = claim_join_bound(G, n, "joins, no dominating vertex", strict=not c4)
                        if n not in least or lo < least[n][0]:
                            least[n] = (lo, G)
    # exact equality cases by characteristic polynomial
    check(charpoly(join([[0, 0], [0, 0]], [[0, 0], [0, 0]])) == [0, 0, -4, 0, 1], "equality", "C4")
    for m in range(1, 12):
        check(charpoly(star(m)) == [0] * (m - 1) + [-m, 0, 1], "equality", "star")
        p = [1]
        for _ in range(m):
            p = [(p[i] if i < len(p) else 0) + (p[i - 1] if i else 0) for i in range(len(p) + 1)]
        p = [-m * (p[i] if i < len(p) else 0) + (p[i - 1] if i else 0) for i in range(len(p) + 1)]
        check(charpoly(complete(m + 1)) == p, "equality", "K_n")

    # observed minimisers 2K1 v (K1 + K_s), n = s + 3
    for n in range(5, 9):
        s = n - 3
        Q = [[0] * (s + 1)] + [[0] + r for r in complete(s)]
        G = join([[0, 0], [0, 0]], Q)
        check(charpoly(G) == charpoly(least[n][1]), "minimisers", "n=%d" % n)

    # E. P3 deletion theorem on all joins of order <= 6
    for n in range(3, 7):
        for a in range(1, n // 2 + 1):
            for A in gs[a]:
                for B in gs[n - a]:
                    G = join(A, B)
                    lo = sminus(G, 20)[0]
                    for t in p3s(G):
                        check(any(lo - sminus(drop(G, {u}), 20)[1] > 1 for u in t), "P3 deletion", "no gain")

    # F. dual certificates (-tr AY)^2 >= m tr Y^2, Y = vv^T
    for k in range(1, 8):
        v = [k] + [-1] * (k * k)
        A = star(k * k)
        av = sum(v[i] * A[i][j] * v[j] for i in range(len(v)) for j in range(len(v)))
        check(av < 0 and av * av == k * k * sum(x * x for x in v) ** 2, "dual", "star")

    # G. larger adversarial joins, orders 9..14
    for _ in range(120):
        side = []
        for k in (rnd.randint(2, 7), rnd.randint(7, 7)):
            d = rnd.choice((1, 3, 5, 7, 9))
            M = [[0] * k for _ in range(k)]
            for i, j in combinations(range(k), 2):
                M[i][j] = M[j][i] = int(rnd.randint(0, 9) < d)
            for i in range(k):                    # remove dominating vertices of the side
                if sum(M[i]) == k - 1:
                    j = (i + 1) % k
                    M[i][j] = M[j][i] = 0
            side.append(M)
        G = join(*side)
        check(not dominating(G), "random joins", "generator")
        claim_join_bound(G, len(G), "random joins", strict=True)

    # H. tamper tests: each false statement must be rejected
    e4 = [[0, 0], [0, 0]]
    c4 = join(e4, e4)
    w = [F(3, 4), F(19, 20), F(3, 4)]
    near = [[x * y for y in w] for x in w]
    g, bc, q4 = F(61, 100), F(923, 1000), F(1, 4)
    tampers = [
        ("bound 4", "s^- > n for C4", lambda: claim_join_bound(c4, 4, "tamper", True)),
        ("bound 4", "s^- >= n for K4 minus an edge", lambda: claim_join_bound(join(e4, complete(2)), 4, "tamper")),
        ("bound 6", "s^- >= n for stars", lambda: claim_join_bound(star(5), 6, "tamper")),
        ("bound 5", "s^- >= n for K5", lambda: claim_join_bound(complete(5), 5, "tamper")),
        ("bound 6", "s^- >= n for 2K1 v (K1+K2) plus 1", lambda: claim_join_bound(least[5][1], 6, "tamper")),
        ("max deletion", "P3 lemma with threshold 6/5", lambda: claim_p3(near, F(6, 5), "tamper")),
        ("not PSD", "P3 lemma for a non-PSD matrix", lambda: claim_p3([[0, 1, 0], [1, 0, 1], [0, 1, 0]], 1, "tamper")),
        ("cell", "16 replaced by 6 in the P3 polynomial",
         lambda: claim_poly_positive([0, -24, 72, -24, -42], F(0), F(1, 2), 40, "tamper")),
        ("pair cost", "heavy block with one block only",
         lambda: claim_block(1, bc, g, g, g, q4, q4, "tamper", 4, 1)),
        ("budget", "heavy block without the budget",
         lambda: claim_block(1, F(1), F(1), F(1), F(1), F(0), F(0), "tamper")),
        ("pair cost", "heavy block with threshold 5",
         lambda: claim_block(1, bc, g, g, g, q4, q4, "tamper", 5)),
        ("isolated", "isolated vertex allowed in H", lambda: check(no_isolated([[0, 0], [0, 0]]), "tamper", "isolated")),
    ]
    rejected = 0
    for why, name, fn in tampers:
        try:
            fn()
        except RuntimeError as ex:
            if why not in str(ex):
                raise RuntimeError("tamper rejected for the wrong reason: " + name)
            rejected += 1
            print("rejected: %-42s (%s)" % (name, why))
            continue
        raise RuntimeError("tamper accepted: " + name)
    COUNT.pop("tamper", None)

    print("structure kinds:", sorted(kinds.items()))
    for n in sorted(least):
        e = sminus(least[n][1])[1] - n
        print("n=%d: least s^- - n over joins without dominating vertex is about %d/1000 (upper end)" % (n, round(e * 1000)))
    for s in sorted(COUNT):
        print("%-30s %d" % (s, COUNT[s]))
    print("checks: %d" % sum(COUNT.values()))
    print("tampers rejected: %d/%d" % (rejected, len(tampers)))
    print("ALL PASS")


if __name__ == "__main__":
    main()
