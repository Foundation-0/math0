"""Exact companion checks for the three Lean modules.

Exact arithmetic over integers and fractions.
Every failed check raises RuntimeError. The output is deterministic JSON.
Run with:  python3 -I -B verify_master_key_trio.py
"""
from fractions import Fraction as Q
from itertools import product
import hashlib
import json


def need(ok, where):
    if not ok:
        raise RuntimeError("check failed: " + repr(where))


# ---------------------------------------------------------------- 1. key

def ip(x, y, gram):
    return sum(x[i] * gram[i][j] * y[j] for i in range(len(x)) for j in range(len(y)))


def key_checks():
    grams = [
        [[Q(1)]],
        [[Q(2), Q(1)], [Q(1), Q(1)]],
        [[Q(1), Q(0)], [Q(0), Q(0)]],  # semidefinite only
    ]
    vals = [Q(-3, 2), Q(0), Q(1, 3), Q(2)]
    params = [Q(1, 5), Q(2, 3), Q(3)]
    n = 0
    for gram in grams:
        dim = len(gram)
        for z in product(vals, repeat=dim):
            for t in product(vals, repeat=dim):
                for h, u in product(params, repeat=2):
                    nz = ip(z, z, gram)
                    zt = [z[i] + t[i] for i in range(dim)]
                    lhs = (nz / u + h * ip(zt, zt, gram)) * (1 + h * u)
                    w = [(1 + h * u) * z[i] + h * u * t[i] for i in range(dim)]
                    rhs = h * ip(t, t, gram) + ip(w, w, gram) / u
                    need(lhs == rhs, ("complete_square", z, t, h, u))
                    need(h * ip(t, t, gram) / (1 + h * u) <= nz / u + h * ip(zt, zt, gram),
                         ("lower", z, t))
                    a = -(h * u) / (1 + h * u)
                    zs = [a * ti for ti in t]
                    zst = [zs[i] + t[i] for i in range(dim)]
                    need(ip(zs, zs, gram) / u + h * ip(zst, zst, gram)
                         == h * ip(t, t, gram) / (1 + h * u), ("attained", t))
                    n += 1
    # unbounded multiples: k*(N - D) <= C fails once k > C/(N - D)
    for N, D, C in [(Q(2), Q(1), Q(7)), (Q(5, 3), Q(3, 2), Q(100, 7))]:
        k = 1
        while k * (N - D) <= C:
            k += 1
        need(k * k * N > k * k * D + C * k, ("archimedean", N, D, C, k))
    # sharpness of the strict gap: Z, U v = v, D(v) = v^2 meets the budget with equality
    gap_cases = 0
    for v in range(-6, 7):
        for k in range(1, 9):
            h, u = Q(1), Q(1)
            t = Q(k * v)
            z = -t / 2
            cost = z * z / u + h * (z + t) * (z + t)
            need(cost == h * (k * k * v * v) / (1 + h * u), ("gap_sharp", v, k))
            gap_cases += 1
    return dict(square_completion=n, gap_sharp=gap_cases)


# ---------------------------------------------------------------- 2. spectral

def F(c, lam):
    d = len(lam)
    s = sum(lam)
    return (s - d * c) ** 2 + 2 * sum((x - c) ** 2 for x in lam)


def Bk(d, k, c):
    return 2 * k * c * c * (d + 2) / Q(d - k + 2)


def lcg(seed):
    while True:
        seed = (seed * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        yield seed


def spectral_checks():
    tight = 0
    perturbed = 0
    rnd = lcg(2026)
    for c in [Q(1, 4), Q(1), Q(3, 7)]:
        for d in range(1, 33):
            for k in range(0, d + 1):
                s = d - k
                e = c + k * c / (s + 2)
                lam = [e] * s + [Q(0)] * k
                need((s + 2) * F(c, lam) == 2 * k * c * c * (s + k + 2), ("tight", c, d, k))
                need(F(c, lam) == Bk(d, k, c), ("tightB", c, d, k))
                tight += 1
                for _ in range(3):
                    rest = [Q(next(rnd) % 41 - 20, 7) for _ in range(s)]
                    zeros = [Q(0)] * k
                    mixed = rest + zeros
                    # scatter zeros: rotate by a pseudo-random amount
                    r = next(rnd) % (d if d else 1)
                    mixed = mixed[r:] + mixed[:r]
                    z = sum(1 for x in mixed if x == 0)
                    need(z >= k, "zero count")
                    need(F(c, mixed) >= Bk(d, k, c), ("bound", c, d, k, mixed))
                    perturbed += 1
    # worked instance d = 4, k = 1, c = 1/4
    lam = [Q(3, 10)] * 3 + [Q(0)]
    need(Bk(4, 1, Q(1, 4)) == Q(3, 20) and F(Q(1, 4), lam) == Q(3, 20), "d4_missing1")
    # second-moment detection and its tightness
    det = 0
    for c in [Q(1, 4), Q(2)]:
        for n in range(0, 10):
            lam = [c] * n + [Q(0)]
            need(sum((x - c) ** 2 for x in lam) == c * c, ("diag tight", n))
            det += 1
    # finite Markov count
    samples = []
    for _ in range(40):
        lam = [Q(next(rnd) % 9, 8) for _ in range(6)]
        samples.append(lam)
    for k in range(0, 7):
        bad = sum(1 for lam in samples if sum(1 for x in lam if x == 0) >= k)
        need(bad * Bk(6, k, Q(1, 4)) <= sum(F(Q(1, 4), lam) for lam in samples), ("markov", k))
    # double count and sandwich
    dc = 0
    for a, b in [(3, 4), (5, 2), (6, 6)]:
        f = [[Q(next(rnd) % 17 - 8, 3) for _ in range(b)] for _ in range(a)]
        rows = sum(sum(r) for r in f)
        cols = sum(sum(f[i][j] for i in range(a)) for j in range(b))
        need(rows == cols, ("double count", a, b))
        dc += 1
    for m, W, Qs in product([Q(-1), Q(0), Q(3, 2), Q(4)], repeat=3):
        if 2 * m <= W <= m + Qs:
            need(m <= Qs, "sandwich")
    return dict(tight=tight, perturbed=perturbed, d4_missing1="3/20",
                diag_tight=det, double_count=dc)


# ---------------------------------------------------------------- 3. Witt

def pmul(A, B):
    out = set()
    for i, j in A:
        for k, l in B:
            out ^= {(i + k, j + l)}
    return out


def ppow(A, n):
    r = {(0, 0)}
    for _ in range(n):
        r = pmul(r, A)
    return r


def translate(A):
    """P(x, y) -> P(1 + x, y + x) over F_2."""
    out = set()
    for i, j in A:
        out ^= pmul(ppow({(0, 0), (1, 0)}, i), ppow({(0, 1), (1, 0)}, j))
    return out


def v0(A):
    return min(i + 2 * j for i, j in A)


def T(A):
    return max(i + 2 * j for i, j in A)


def D(A):
    return max(i + 4 * j for i, j in A)


G = {(0, 2), (1, 1), (2, 1)}
H = {(0, 1), (2, 0), (3, 0)}
X = {(1, 0), (2, 0)}


def threshold(g, pole, cap=None):
    """Least T at which the translated truncation columns become dependent over F_2."""
    rows = {}
    for i in range(g):
        for j in range((g - i + 1) // 2):
            rows[(i, j)] = len(rows)
    bound = 2 * g
    cols = sorted((max(i + 2 * j, i + 4 * j - g) if pole else i + 2 * j, i, j)
                  for i in range(bound + 1) for j in range((bound - i) // 2 + 1)
                  if i + 2 * j >= g)
    piv = {}
    for t, i, j in cols:
        if cap is not None and i + 4 * j > cap:
            continue
        row = 0
        for (a, b) in translate({(i, j)}):
            if a + 2 * b < g:
                row ^= 1 << rows[(a, b)]
        while row:
            hb = row.bit_length() - 1
            if hb not in piv:
                piv[hb] = row
                break
            row ^= piv[hb]
        else:
            return t
    return None


def none_below(g, t, d):
    box = [(i, j) for i in range(t + 1) for j in range(t // 2 + 1)
           if g <= i + 2 * j <= t and i + 4 * j <= d]
    for mask in range(1, 1 << len(box)):
        P = {box[k] for k in range(len(box)) if mask >> k & 1}
        if v0(translate(P)) >= g:
            return False
    return True


def witt_checks():
    need((v0(G), v0(translate(G)), T(G), D(G)) == (3, 3, 4, 8), "G")
    need((v0(H), v0(translate(H)), T(H), D(H)) == (2, 2, 3, 4), "H")
    need((v0(X), v0(translate(X)), T(X), D(X)) == (1, 1, 2, 2), "X")
    res5 = [{(0, 0)}, X, H, pmul(H, X), pmul(H, H)]
    res3 = [{(0, 0)}, X, H]
    for g in range(1, 51):
        a, b = threshold(g, False), threshold(g, True)
        need((a, b) == ((4 * g + 2) // 3, (7 * g + 4) // 5), ("threshold", g, a, b))
        P = pmul(ppow(pmul(G, H), g // 5), res5[g % 5])
        need(P and v0(P) >= g and v0(translate(P)) >= g and T(P) <= b and D(P) <= b + g,
             ("pole witness", g))
        P = pmul(ppow(G, g // 3), res3[g % 3])
        need(P and v0(P) >= g and v0(translate(P)) >= g and T(P) <= a, ("finite witness", g))
    caps = 0
    for g in range(1, 21):
        for d in range(4 * g + 1):
            want = None if d < 2 * g else max((4 * g + 2) // 3, (8 * g - d + 3) // 4)
            need(threshold(g, False, d) == want, ("region", g, d, want))
            caps += 1
    exhaustive = 0
    for g in range(1, 7):
        tp = (7 * g + 4) // 5 - 1
        tf = (4 * g + 2) // 3 - 1
        need(none_below(g, tp, tp + g) and none_below(g, tf, 2 * tf), ("none below", g))
        need(not none_below(g, tp + 1, tp + 1 + g), ("control", g))
        exhaustive += 1
    equal = [g for g in range(0, 400) if (4 * g + 2) // 3 == (7 * g + 4) // 5]
    need(equal == [0, 1, 2, 4, 5, 7, 10], ("jump set", equal))
    for g in range(0, 400):
        need(g // 15 <= (7 * g + 4) // 5 - (4 * g + 2) // 3, ("jump size", g))
    return dict(thresholds_checked_through=50, independent_caps=caps,
                exhaustive_lower_g_le=6, equal_thresholds=equal)


# ---------------------------------------------------------------- 4. sparse rationality

def sparse_checks():
    cyc = {}
    for d in range(1, 13):
        fix = [sum(1 for i in range(d) if (i + j) % d == i) for j in range(d)]
        need(sum(fix) == d, ("burnside mean one", d))
        delta = Q(sum(1 for f in fix if f >= d), d)
        need(1 * d * delta == 1, ("boundary equality", d))
        cyc[str(d)] = str(delta)
    s3 = []
    for p in [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]:
        s3.append(sum(1 for i, x in enumerate(p) if i == x))
    need(sum(s3) == 6, "S3 mean")
    primes = [q for q in range(3, 400) if all(q % k for k in range(2, q))]
    roots = [q for q in primes if any((x * x + 1) % q == 0 for x in range(q))]
    need(roots == [q for q in primes if q % 4 == 1], "gaussian law")
    need((len(roots), len(primes)) == (37, 77), "gaussian counts")
    # degree-one collapse on a grid: alpha*delta > 1/2 and alpha*d*delta <= 1 force d = 1
    grid = 0
    for an, dn, d in product(range(1, 9), range(1, 9), range(1, 6)):
        alpha, delta = Q(an, 8), Q(dn, 8)
        if alpha * delta > Q(1, 2) and alpha * d * delta <= 1:
            need(d == 1, ("collapse", alpha, delta, d))
            grid += 1
    return dict(cyclic_density=cyc, S3=sorted(s3), split_sample=[len(roots), len(primes)],
                collapse_cases=grid)


# ---------------------------------------------------------------- 5. weighted dependence

def weighted_checks():
    cs = 0
    rnd = lcg(7)
    for a in range(1, 7):
        for _ in range(30):
            v = [next(rnd) % 11 - 5 for _ in range(a)]
            r = [Q(next(rnd) % 13, 1 + next(rnd) % 5) for _ in range(a)]
            W = sum(abs(Q(x)) * ri for x, ri in zip(v, r))
            S2 = sum(Q(x) * x * ri * ri for x, ri in zip(v, r))
            need(W * W <= a * S2, ("cauchy", v, r))
            beta = Q(1, 10 ** 40)
            need(4 * beta * W * W <= 4 * a * beta * S2, "loewner")
            cs += 1
    # theta -> 1/3: (1+theta)/theta decreases to 4 and stays above it
    for n in range(4, 200):
        th = Q(1, 3) - Q(1, n)
        need((1 + th) / th > 4, ("theta", n))
    need((1 + Q(1, 3)) / Q(1, 3) == 4, "theta limit")
    # retained tilt on the grid used for the extraction bound
    ret = 0
    for c in [2, 3, 10 ** 38]:
        for M in range(2, 46, 2):
            for m in range(M // 2, M + 1):
                b = Q(1)
                t = b * M - c * (M - m)
                if t < 0:
                    continue
                if 2 * m < M:
                    continue
                need(Q(t) / (b * M) + Q(M, m) <= 2, ("retained", c, M, m))
                ret += 1
    for x, y, s in product([Q(-2), Q(0), Q(1, 2), Q(3)], repeat=3):
        if x + y <= 2 * s and y >= 0:
            need(x * y <= s * s, "paired")
    need(Q(3, 4) * Q(3, 2) == Q(9, 8), "unpaired 9/8")
    return dict(cauchy_cases=cs, retained=ret, unpaired="9/8", coefficient="4")


def main():
    out = dict(key=key_checks(), spectral=spectral_checks(), witt=witt_checks(),
               sparse=sparse_checks(), weighted=weighted_checks())
    text = json.dumps(out, indent=1, sort_keys=True)
    print(text)
    print("sha256(report) = " + hashlib.sha256(text.encode()).hexdigest())


if __name__ == "__main__":
    main()
