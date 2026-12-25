"""Exact verifier for the k = 2 non-split theorem: gap_2(G) > 2 - sqrt(2). int/Fraction only.

Rechecks the hand lemmas, then audits the exact C++ certificate: file hashes, per-level totals,
an independent replay of levels m <= REPLAY with frontier digests, and exact re-certification of
every listed witness, nearest pruned graph and boundary tie. The full search is not rerun here."""
import hashlib
import re
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
R2LO, R2HI = Q(141421356, 10**8), Q(141421357, 10**8)
SHA = {"bfs_exact.cpp": "1fce99d68c2c14f2616ebf20b1b8b6107bc69dda9ef8188cf04ff9baaed1f198",
       "cert_exact.txt": "291f9cbd850b0e0ddabcc4ef2cc7fbe459a19a70977e9067560fe7b34843ef40"}
REPLAY = 9
LIMITS = (29, 11, 5)


def need(ok, what):
    if not ok:
        raise SystemExit("FAIL " + what)


def lap(n, edges, diag=None):
    m = [[0] * n for _ in range(n)]
    for i, d in enumerate(diag or ()):
        m[i][i] = d
    for i, j in edges:
        m[i][i] += 1
        m[j][j] += 1
        m[i][j] -= 1
        m[j][i] -= 1
    return m


def charpoly(a):
    """Faddeev-LeVerrier, leading coefficient first, integer matrix."""
    n = len(a)
    c, m = [1], [[0] * n for _ in range(n)]
    for k in range(1, n + 1):
        for i in range(n):
            m[i][i] += c[-1]
        m = [[sum(r[t] * m[t][j] for t in range(n) if r[t]) for j in range(n)] for r in a]
        tr = sum(m[i][i] for i in range(n))
        need(tr % k == 0, "charpoly division")
        c.append(-tr // k)
    return c


def above(p, x):
    """Roots > x with multiplicity: Descartes on p(X+x), exact for real-rooted p."""
    c = list(p)
    n = len(c)
    for i in range(1, n):
        for j in range(1, n - i + 1):
            c[j] += x * c[j - 1]
    s = [v > 0 for v in c if v != 0]
    return sum(s[i] != s[i + 1] for i in range(len(s) - 1))


def atleast(p, x):
    """Roots >= x with multiplicity, x integer."""
    c, z = list(p), 0
    while sum(v * x ** (len(c) - 1 - i) for i, v in enumerate(c)) == 0:
        for i in range(1, len(c)):
            c[i] += x * c[i - 1]
        c.pop()
        z += 1
    return z + above(c, x)


def upper(p, k, hi, steps=26):
    """Rational upper bound for the k-th largest root, dyadic bisection on [0, hi]."""
    lo, hi = Q(0), Q(hi)
    need(above(p, hi) < k, "bracket")
    for _ in range(steps):
        mid = (lo + hi) / 2
        if above(p, mid) < k:
            hi = mid
        else:
            lo = mid
    return hi


def s2_upper(p, n):
    return upper(p, 1, n) + upper(p, 2, n)


def is_split(n, edges):
    d = [0] * n
    for i, j in edges:
        d[i] += 1
        d[j] += 1
    d.sort(reverse=True)
    w = sum(d[i] >= i for i in range(n))
    return sum(d[:w]) == w * (w - 1) + sum(d[w:])


def polymul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def polyadd(*ps):
    n = max(map(len, ps))
    return [sum(p[i - n + len(p)] for p in ps if i - n + len(p) >= 0) for i in range(n)]


def power(p, k):
    r = [1]
    for _ in range(k):
        r = polymul(r, p)
    return r


def two_hub(a, c, t):
    e = [(0, 2 + i) for i in range(a)] + [(1, 2 + a + i) for i in range(c)]
    e += [(h, 2 + a + c + i) for h in (0, 1) for i in range(t)]
    return 2 + a + c + t, e


def check_small():
    cache, seen, bad1, bad2, cnt = {}, set(), 0, 0, 0
    for n in (4, 5, 6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            e = [pairs[i] for i in range(len(pairs)) if mask >> i & 1]
            if is_split(n, e):
                continue
            cnt += 1
            m = lap(n, e)
            p, d2 = tuple(charpoly(m)), sorted(m[i][i] for i in range(n))[-2]
            if p[-2] and (p, d2) not in seen:
                seen.add((p, d2))
                need(atleast(p, d2) >= 2, "mu_2 >= d_2")
            if p not in cache:
                m = len(e)
                cache[p] = (above(p, m) > 0, s2_upper(p, n) >= m + 1 + R2LO)
            bad1 += cache[p][0]
            bad2 += cache[p][1]
    need(bad1 == 0 and bad2 == 0, "small graphs")
    print("PASS labelled non-split graphs n=4..6:", cnt, "spectra:", len(cache),
          "gap_1>=1, gap_2>2-sqrt2, connected mu_2>=d_2")


def check_three_hubs():
    subsets = [s for r in (1, 2, 3) for s in combinations(range(3), r)]
    cnt = [0] * 5
    for t, x, y, z in product(range(5), repeat=4):
        a, b, c = 4 - t - x - y, 4 - t - x - z, 4 - t - y - z
        if min(a, b, c) < 0:
            continue
        cols = [s for s, k in zip(subsets, (a, b, c, x, y, z, t)) for _ in range(k)]
        n = 3 + len(cols)
        p = charpoly(lap(n, [(h, 3 + j) for j, s in enumerate(cols) for h in s]))
        need(s2_upper(p, n) < 12 - Q(74181, 10**5), "three hubs")
        cnt[t] += 1
    need(cnt == [42, 23, 11, 4, 1], "pattern counts")
    print("PASS d3<=5: every 3-hub 12-edge pattern has m-S_2 > 0.74181, patterns:", sum(cnt), cnt)


def check_two_hub():
    cnt = 0
    x = [1, 0]
    for a, c, t in product(range(7), range(7), range(6)):
        if c > a or a == 0 or not (t >= 2 or c >= 1):
            continue
        n, e = two_hub(a, c, t)
        p = charpoly(lap(n, e))
        am, cm, one, two = [-1, a + 1], [-1, c + 1], [-1, 1], [-1, 2]
        if c and t:
            g = polyadd(polymul(polymul(x, two), polymul(am, cm)),
                        polymul([-t], polymul(power(one, 2), [-2, a + c + 2])),
                        polymul([-t * t], power(one, 2)))
            q = polymul(polymul(x, g), polymul(power([1, -1], a + c - 2), power([1, -2], t - 1)))
            need(p == [-v for v in q], "quartic factorization")
        elif t:
            g = polyadd(polymul(polymul(x, two), am), polymul([-t], polymul(one, [-2, a + 2])),
                        polymul([-t * t], one))
            q = polymul(polymul(x, g), polymul(power([1, -1], a - 1), power([1, -2], t - 1)))
            need(p == q or p == [-v for v in q], "cubic factorization")
        need(s2_upper(p, n) < len(e) + 1 + R2LO, "two hub gap")
        cnt += 1
    print("PASS two-hub characteristic polynomial and gap_2 instances:", cnt)
    cnt = 0
    for a, c, t in product(range(6), range(6), range(6)):
        if c <= a and c + t >= 2:
            n, e = two_hub(a, c, t)
            need(atleast(charpoly(lap(n, e + [(0, 1)])), c + t + 1) >= 2, "joined hubs")
            cnt += 1
    print("PASS mu_2>=d_2 on joined two-hub graphs:", cnt)
    for pp in (1, 2, 5, 10, 20):
        n, e = two_hub(pp, 0, 2)
        p = charpoly(lap(n, e))
        cubic = [1, -(n + 3), 4 * n - 2, -2 * n]
        need(p == polymul(polymul(x, polymul(power([1, -1], pp - 1), [1, -2])), cubic), "Q_p")
        need(above(cubic, 2 - R2LO) == 3, "Q_p root")
        need(above(cubic, 2 - R2LO + Q(2, n)) == 2, "Q_p convergence")
    print("PASS Q_p cubic: 2-sqrt2 < gap_2(Q_p) <= 2-sqrt2+2/n for p=1,2,5,10,20")


def check_univariate():
    """(1+y)(2+y)(1-y^2)w^2 < (1-w)(2-w)(1-w^2)y^2, y=w+sqrt2-1, 0<=w<=2-sqrt2."""
    cells, k0, k1 = 200, R2LO - 1, R2HI - 1
    top = 2 - R2LO
    for i in range(cells):
        w0, w1 = top * i / cells, top * (i + 1) / cells
        left = (1 + w1 + k1) * (2 + w1 + k1) * (1 - (w0 + k0) ** 2) * w1 ** 2
        right = (1 - w1) * (2 - w1) * (1 - w1 ** 2) * (w0 + k0) ** 2
        need(left < right, "univariate")
    print("PASS univariate two-hub inequality, exact interval cells:", cells)


def check_limit():
    path = [(0, 1), (1, 2), (2, 3)]
    for d in product((0, 1), repeat=4):
        if d != (1, 1, 1, 1):
            need(above(charpoly(lap(4, path, d)), 5 - Q(637, 1000)) == 0, "P4 limit")
    for tree in (path + [(3, 4)], [(0, 1), (0, 2), (0, 3), (3, 4)]):
        need(above(charpoly(lap(5, tree, (1,) * 5)), 6 - Q(4, 5)) == 0, "n=5 trees")
    for t, v in ((1, Q(3, 4)), ):
        need(above(charpoly(lap(3, [(0, 1), (0, 2)], (0, t, 0))), 4 - v) == 0, "P3 one leaf")
    need(charpoly(lap(3, [(0, 1), (1, 2)], (1, 0, 1))) == polymul([1, -2], [1, -4, 2]), "P3")
    need(charpoly(lap(5, path + [(3, 4)])) == polymul([1, 0], [1, -8, 21, -20, 5]), "P5")
    fork = charpoly(lap(5, [(0, 1), (0, 2), (0, 3), (3, 4)]))
    need(fork == polymul([1, 0], polymul([1, -1], [1, -7, 13, -5])), "fork")
    need(all(k + Q(q - 1, k) <= q - 1 + Q(1, q - 2) for q in range(6, 60) for k in range(2, q - 1)), "tree degrees")
    need(above(charpoly(lap(4, [(0, 1), (0, 2), (0, 3)], (0, 1, 1, 1))), 5 - Q(697, 1000)) == 0, "K13")
    g = 2 - R2LO
    need(Q(637, 1000) - Q(33) / (30 * (30 - Q(4363, 1000))) > g, "P4 error term")
    need(Q(697, 1000) - Q(46, 30 * 14) > g, "generic error term b<=16")
    need(Q(3, 4) - Q(46, 30 * 14) > g and Q(69, 49) ** 2 < 2, "constants")
    need(3 - (1 + Q(17, 30)) / 14 > g and 1 - Q(1, 30 * 14) > 0, "generic error term b>=17")
    print("PASS large-hub lemma constants for d1>=30, d2<=11, d3<=5")
    for d in range(1, 6):
        need((12 - d) ** 2 > 4 * (1 + R2HI) * d, "d2 threshold")
    print("PASS d2>=12 perturbation threshold for d3=1..5")


# ---- exact weighted quotient graphs: (multiplicities, 0/1 class adjacency)
def decode(h):
    k = bytes.fromhex(h) if isinstance(h, str) else h
    c = k[0]
    total, ix, a = c * (c - 1) // 2, 0, [[0] * c for _ in range(c)]
    for i in range(c):
        for j in range(i):
            by = ix // 8
            width = total % 8 if by == total // 8 else 8
            a[i][j] = a[j][i] = k[1 + c + by] >> (width - 1 - ix % 8) & 1
            ix += 1
    return list(k[1:1 + c]), a


def degrees(m, a):
    return [sum(x for x, y in zip(m, row) if y) for row in a]


def edges_of(m, a):
    return sum(x * y for x, y in zip(m, degrees(m, a))) // 2


def degree_list(m, a):
    return sorted((d for d, x in zip(degrees(m, a), m) for _ in range(x)), reverse=True)


def split_degrees(d):
    w = sum(x >= i for i, x in enumerate(d))
    return sum(d[:w]) == w * (w - 1) + sum(d[w:])


def quotient_poly(m, a):
    d, n = degrees(m, a), len(m)
    return charpoly([[d[i] if i == j else -m[j] * a[i][j] for j in range(n)] for i in range(n)])


def inertia(m, a, q):
    """(neg, zero) of M(q) = p D - r K, q = p/r, by rational LDL^T; neg = #{eigenvalues of R > q}."""
    q, n, d = Q(q), len(m), degrees(m, a)
    p, r = q.numerator, q.denominator
    x = [[Q(m[i] * (p - r * d[i]) if i == j else r * m[i] * m[j] * a[i][j]) for j in range(n)] for i in range(n)]
    neg = 0
    while x:
        k = next((i for i in range(len(x)) if x[i][i]), None)
        if k is None:
            pair = next(((i, j) for i in range(len(x)) for j in range(i) if x[i][j]), None)
            if pair is None:
                return neg, len(x)
            k, j = pair
            x[k] = [u + v for u, v in zip(x[k], x[j])]
            for row in x:
                row[k] += row[j]
        piv = x[k]
        neg += piv[k] < 0
        x = [[row[j] - row[k] * piv[j] / piv[k] for j in range(len(x)) if j != k]
             for i, row in enumerate(x) if i != k]
    return neg, 0


def sum_two(m, a, e1, e2):
    v = [e1, e2] + [Q(d) for d, x in zip(degrees(m, a), m) for _ in range(min(2, x - 1))]
    return sum(sorted(v, reverse=True)[:2])


def enclose(m, a, bits=30):
    """Rational [lo, hi] around S_2, width at most 2^(1-bits), proved by inertia of M(q)."""
    p, top = quotient_poly(m, a), sum(m) + 1
    lo, hi = [], []
    for k in (1, 2):
        x, y = 0, top << bits
        while y - x > 1:
            z = (x + y) // 2
            if above(p, Q(z, 1 << bits)) < k:
                y = z
            else:
                x = z
        x, y = Q(x - 1, 1 << bits), Q(y + 1, 1 << bits)
        need(sum(inertia(m, a, y)) < k <= inertia(m, a, x)[0], "inertia enclosure")
        lo.append(x)
        hi.append(y)
    return sum_two(m, a, *lo), sum_two(m, a, *hi)


def over(e, s):
    """e - s > 2 - sqrt(2), exactly, for rational s."""
    r = 2 + s - e
    return r <= 0 or r * r < 2


def divide(p, f):
    """Quotient of p by monic f if the division is exact, else None."""
    r, k = list(p), len(f) - 1
    for i in range(len(r) - k):
        for t in range(1, k + 1):
            r[i + t] -= f[t] * r[i]
    return None if any(r[-k:]) else r[:-k]


def exact_tie(m, a):
    """Proves m(H) - S_2(H) = 2 - sqrt(2), that is S_2 = N + (j + sqrt 2) with N, j integers.

    The two numbers N and theta = j + sqrt 2 must be the two largest eigenvalues of L(H), counted with
    multiplicity. One copy of N and one copy of (X-j)^2-2 are removed from the quotient polynomial.
    Everything left (extra copies, the conjugate j - sqrt 2, the other roots, the twin degrees) must
    then lie at or below the smaller of N and theta.
      N <= j+1 (N < theta): nothing left may exceed N, so no second copy of theta, and the removed
        conjugate j - sqrt 2 must not exceed N, which for integers means j - N <= 1.
      N >= j+2 (N > theta): extra copies of theta tie with theta and are allowed. Whatever is left
        once every copy of the quadratic is gone must stay below j + sqrt 2 (tested at j + R2LO)."""
    e, p = edges_of(m, a), quotient_poly(m, a)
    twins = [d for d, x in zip(degrees(m, a), m) if x > 1]
    for j in range(e - 1):
        big, quad = e - 2 - j, [1, -2 * j, j * j - 2]
        f = divide(p, [1, -big])
        f = f and divide(f, quad)
        if not f:
            continue
        extra = 0
        while len(f) > 2 and divide(f, quad):
            f, extra = divide(f, quad), extra + 1
        if big <= j + 1:
            low = Q(big)
            ok = extra == 0 and j - big <= 1
        else:
            low = j + R2LO
            ok = True
        if ok and above(f, low) == 0 and all(d <= low for d in twins):
            return True
    return False


def reduce_twins(m, a):
    seen = {}
    for i, row in enumerate(a):
        seen.setdefault(tuple(row), []).append(i)
    groups = list(seen.values())
    return ([sum(m[i] for i in g) for g in groups],
            [[a[g[0]][h[0]] for h in groups] for g in groups])


MASK = (1 << 64) - 1


def canon(m, a):
    n, nb = len(m), [[j for j, y in enumerate(row) if y] for row in a]

    def rank(c):
        u = {v: i for i, v in enumerate(sorted(set(c)))}
        return [u[v] for v in c], len(u)

    def mix(v):
        x = (v + 1) * 0x9E3779B97F4A7C15 & MASK
        x ^= x >> 31
        x = x * 0xBF58476D1CE4E5B9 & MASK
        return x ^ x >> 29

    def refine(c):
        c, k = rank(c)
        while True:
            h = [mix(v) for v in c]
            c, k2 = rank([c[i] << 56 | (sum(h[j] for j in nb[i]) & MASK) >> 8 for i in range(n)])
            if k2 == k:
                return c
            k = k2

    def leaves(c):
        t = min((v for v in c if c.count(v) > 1), default=None)
        if t is None:
            pos = sorted(range(n), key=c.__getitem__)
            bits = [a[pos[i]][pos[j]] for i in range(n) for j in range(i)]
            out = [n] + [m[i] for i in pos]
            for i in range(0, len(bits) // 8 * 8 + 1, 8):
                x = 0
                for b in bits[i:i + 8]:
                    x = 2 * x + b
                out.append(x)
            yield bytes(out)
            return
        done = []
        for i in range(n):
            if c[i] != t or any(m[i] == m[d] and all(a[i][j] == a[d][j] for j in range(n) if j not in (i, d))
                                   for d in done):
                continue
            done.append(i)
            yield from leaves(refine([2 * v + (j != i) for j, v in enumerate(c)]))

    return min(leaves(refine([d * 1000 + x for d, x in zip(degrees(m, a), m)])))


def extensions(m, a):
    def peel(m, a, i):
        if m[i] == 1:
            return m, a, i
        m, a = m[:i] + [m[i] - 1] + m[i + 1:] + [1], [r + [r[i]] for r in a]
        return m, a + [a[i][:]], len(m) - 1

    for i in range(len(m)):
        m1, a1, x = peel(list(m), [r[:] for r in a], i)
        n = len(m1)
        yield m1 + [1], [r + [int(j == x)] for j, r in enumerate(a1)] + [[int(j == x) for j in range(n + 1)]]
        for j in range(i, len(m)):
            if a[i][j] or (i == j and m[i] < 2):
                continue
            m2, a2 = list(m1), [r[:] for r in a1]
            y = i
            if i != j or m2[i] > 1:
                m2, a2, y = peel(m2, a2, j)
            a2[x][y] = a2[y][x] = 1
            yield m2, a2


def digest(level):
    return hashlib.sha256(b"".join(bytes([len(k)]) + k for k in level)).hexdigest()


def locate(name):
    for d in (HERE / "work", HERE):
        if (d / name).is_file():
            return d / name
    raise SystemExit("FAIL missing " + name)


def check_tie_controls():
    """Negative controls: graphs whose two largest eigenvalues are both j + sqrt 2 are not ties."""
    theta = decode(bytes.fromhex("0701010101010101302a16"))
    paths = [1] * 8, [[int(abs(i - j) == 1 and i // 4 == j // 4) for j in range(8)] for i in range(8)]
    need(quotient_poly(*theta) == polymul(polymul([1, 0], polymul([1, -1], [1, -3])), power([1, -6, 7], 2)),
         "theta spectrum")
    need(quotient_poly(*paths) == polymul(polymul(power([1, 0], 2), power([1, -2], 2)), power([1, -4, 2], 2)),
         "P4 + P4 spectrum")
    for name, g in (("theta(2,3,3)", theta), ("P4 + P4", paths)):
        need(not split_degrees(degree_list(*g)), name + " is non-split")
        need(not exact_tie(*g), name + " must not be a tie")
        need(enclose(*g, 40)[0] > edges_of(*g) - 2 + R2HI, name + " has m - S_2 < 2 - sqrt 2")
    print("PASS exact_tie rejects theta(2,3,3) and P4 + P4: their two largest eigenvalues coincide")


def check_certificate():
    for name, want in SHA.items():
        need(hashlib.sha256(locate(name).read_bytes()).hexdigest() == want, "sha256 " + name)
    text = locate("cert_exact.txt").read_text("ascii")
    need(text.startswith("exact search D1=29 D2=11 D3=5 ") and text.endswith("\nCERTIFIED\n"), "certificate frame")
    first = re.search(r"^m=1 kept=1 sha256=(\w{64})$", text, re.M).group(1)
    rows = re.findall(r"^m=(\d+) kept=(\d+) nonsplit=(\d+) children=(\d+) pruned=(\d+) below=(\d+) undecided=(\d+) "
                      r"maxclasses=\d+ mingap>=(none|\d+/1000000000) witness=(\w+) sha256=(\w{64})$", text, re.M)
    ties = re.findall(r"^undecided m=(\d+) key=(\w+)$", text, re.M)
    near = re.findall(r"^nearest-pruned m=(\d+) m-S2>=(\d+/\d+) key=(\w+)$", text, re.M)
    num = [[int(v) for v in r[:7]] for r in rows]
    need([r[0] for r in num] == list(range(2, 44)), "levels")
    need(num[-1][1] == 0 and all(r[1] for r in num[:-1]), "termination")
    need(all(r[1] == r[5] + r[6] for r in num) and sum(r[6] for r in num) == len(ties), "level bookkeeping")
    kept, bad, child, cut = 1 + sum(r[1] for r in num), sum(r[2] for r in num), sum(r[3] for r in num), sum(r[4] for r in num)
    need("total %d frontier-empty-at 43\n" % kept in text, "total")
    need("children %d retained %d pruned-certified %d pruned-uncertified 0 nonsplit %d nonsplit-uncertified 0 "
         "undecided-kept %d\n" % (child, child - cut, cut, bad, len(ties)) in text, "summary")
    print("PASS certificate hashes and totals: kept", kept, "nonsplit", bad, "children", child, "pruned", cut,
          "last level 43")

    level = [canon([1, 1], [[0, 1], [1, 0]])]
    need(digest(level) == first, "digest m=1")
    for r, row in zip(num[:REPLAY - 1], rows):
        new, count = set(), 0
        for k in level:
            for g in extensions(*decode(k)):
                g = reduce_twins(*g)
                d = degree_list(*g)
                if all(x <= y for x, y in zip(d, LIMITS)):
                    count += 1
                    new.add(canon(*g))
        level = []
        for k in sorted(new):
            g = decode(k)
            lo, hi = enclose(*g)
            need(edges_of(*g) == r[0], "edge count")
            if over(r[0], hi):
                continue
            need(not over(r[0], lo) or exact_tie(*g), "replay decision")
            level.append(k)
        bad = sum(not split_degrees(degree_list(*decode(k))) for k in level)
        need([len(level), bad, count] == r[1:4] and digest(level) == row[9], "replay level %d" % r[0])
    print("PASS independent Fraction replay: children, kept, nonsplit and sha256 agree for m <=", REPLAY)

    c8 = [(m, k) for m, k in ties if m == "8"]
    need(len(c8) == 1, "C8 listed")
    g = decode(c8[0][1])
    need(g[0] == [1] * 8 and degrees(*g) == [2] * 8 and exact_tie(*g), "C8")
    x = [1, 0]
    quad = [1, -4, 2]
    need(quotient_poly(*g) == polymul(polymul(x, [1, -4]), polymul(power([1, -2], 2), polymul(quad, quad))), "C8 spectrum")
    print("PASS C8 is kept and has m-S_2 = 2-sqrt(2) exactly")
    for m, k in ties:
        g = decode(k)
        need(edges_of(*g) == int(m) and exact_tie(*g), "tie " + k)
        need(split_degrees(degree_list(*g)) or over(int(m) + 3, enclose(*g, 12)[1]), "tie gap")
    print("PASS undecided graphs, all exact ties m-S_2 = 2-sqrt(2), all kept:", len(ties))

    low = None
    for m, v, k in near:
        g = decode(k)
        hi = enclose(*g, 40)[1]
        need(edges_of(*g) == int(m) and over(int(m), hi) and int(m) - hi > Q(v) - Q(1, 10**9), "nearest pruned " + k)
        if low is None or Q(v) < low[0]:
            low = (Q(v), int(m), int(m) - hi, k)
    need(low[1] == 19 and Q(1897, 10**8) < low[2] - 2 + R2LO and low[2] - 2 + R2HI < Q(1899, 10**8), "closest pruned")
    print("PASS nearest pruned graph of each level re-certified:", len(near), "closest m =", low[1], "key", low[3],
          "margin in (1.897e-5, 1.899e-5)")

    best = None
    for r in rows:
        if r[7] == "none":
            continue
        g = decode(r[8])
        m, (lo, hi) = int(r[0]), enclose(*g, 40)
        need(edges_of(*g) == m and not split_degrees(degree_list(*g)), "witness")
        need(over(m + 3, hi) and Q(r[7]) < m + 3 - lo and m + 3 - hi < Q(r[7]) + Q(4, 10**9), "witness gap")
        if best is None or Q(r[7]) < best[0]:
            best = (Q(r[7]), m, g)
    v, m, g = best
    need("min non-split gap_2>=%d/1000000000 " % (v * 10**9) in text, "global minimum")
    need(m == 31 and sorted(zip(g[0], degrees(*g))) == [(1, 2), (1, 29), (2, 2), (27, 1)], "C4 + 27 pendants")
    lo, hi = enclose(*g, 60)
    root = isqrt(2 * 10**32)
    need(Q(610054131486, 10**12) < m + 3 - hi and m + 3 - lo < Q(610054131487, 10**12), "minimum value")
    print("PASS global minimum: C4 + 27 pendants at one vertex, m = 31, gap_2 in (0.610054131486, 0.610054131487),",
          "margin over 2-sqrt(2) >", "0.0" + str(int((m + 3 - hi - 2) * 10**16) + root)[:5])


if __name__ == "__main__":
    check_small()
    check_three_hubs()
    check_two_hub()
    check_univariate()
    check_limit()
    check_tie_controls()
    check_certificate()
    print("ALL PASS")
