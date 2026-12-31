"""Exact finite verifier for MANUSCRIPT.md (int / Fraction only).

Each check exercises a finite instance of one step of the manuscript.  The
asymptotic theorems are proved in the manuscript, not by this program.
Usage: verify_szz_powers.py [--json]
"""
import json
import sys
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, factorial


class Failure(Exception):
    pass


def need(condition, message):
    if not condition:
        raise Failure(message)


# ---------- basic graph tools ----------
def all_graphs(n):
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        yield [e for i, e in enumerate(pairs) if mask >> i & 1]


def distances(n, edges):
    """All-pairs distances; unreachable pairs get the value n + 99."""
    far = n + 99
    d = [[0 if i == j else far for j in range(n)] for i in range(n)]
    for u, v in edges:
        d[u][v] = d[v][u] = 1
    for k in range(n):
        for i in range(n):
            for j in range(n):
                if d[i][k] + d[k][j] < d[i][j]:
                    d[i][j] = d[i][k] + d[k][j]
    return d


def cap(d, r):
    return [[min(x, r + 1) for x in row] for row in d]


def subdivide(n, edges, ell):
    """ell-subdivision; branch vertices are 0..n-1."""
    out, nxt = [], n
    for u, v in edges:
        walk = [u] + list(range(nxt, nxt + ell)) + [v]
        nxt += ell
        out.extend(zip(walk, walk[1:]))
    return nxt, out


def nonempty_subsets(n):
    for k in range(1, n + 1):
        yield from combinations(range(n), k)


def representatives(dr, A, n):
    """One vertex outside A for each capped-distance pattern on A."""
    seen = {}
    for w in range(n):
        if w not in A:
            seen.setdefault(tuple(dr[w][a] for a in A), w)
    return list(seen.values())


# ---------- Part II: Problem 8 ----------
def check_decode():
    """Lemma 7: d_{r+1} on A is determined by d_r on A + representatives."""
    cases = 0
    for n in (3, 4, 5):
        for edges in all_graphs(n):
            d = distances(n, edges)
            for r in (1, 2):
                dr, dn = cap(d, r), cap(d, r + 1)
                for A in nonempty_subsets(n):
                    pool = list(A) + representatives(dr, A, n)
                    for u, v in combinations(A, 2):
                        if dr[u][v] <= r:
                            got = dr[u][v]
                        elif any(dr[u][w] <= 1 and dr[w][v] <= r for w in pool):
                            got = r + 1
                        else:
                            got = r + 2
                        need(got == dn[u][v], "decode mismatch")
                        cases += 1
    return cases


def check_relabel():
    """Lemma 7: the s! labellings of the representatives are distinct."""
    cases = 0
    for edges in all_graphs(5):
        d1 = cap(distances(5, edges), 1)
        for A in ((0, 1), (0, 1, 2)):
            W = representatives(d1, A, 5)
            images = set()
            for order in permutations(W):
                verts = list(A) + list(order)
                images.add(tuple(tuple(d1[x][y] for y in verts) for x in verts))
            need(len(images) == factorial(len(W)), "labellings collide")
            cases += 1
    return cases


def check_partitions():
    """Lemma 6: S(n,m) m! <= n! C(n-1,m-1) <= n! 2^n."""
    cases = 0
    row = [1]
    for n in range(1, 61):
        row = [0] + [(m * row[m] if m < n else 0) + row[m - 1] for m in range(1, n + 1)]
        for m in range(1, n + 1):
            middle = factorial(n) * comb(n - 1, m - 1)
            need(row[m] * factorial(m) <= middle, "partition bound")
            need(middle <= factorial(n) * 2 ** n, "composition bound")
            cases += 1
    return cases


def check_auxiliary():
    """Lemma 6 (repaired): K_2 collision for w in A; trace injectivity and
    exact d_r recovery for w notin A; corrected bound |profiles| <= |traces| + |A|."""
    cases = 0
    # (i) K_2 collision: w in A cannot be separated from a distance-1 neighbour
    # by the trace on A x {1..r}.  G = K_2, A = {x}: both (x,0) and (y,0) have
    # trace {(x,1),...,(x,r)} yet d_r(x,x)=0 and d_r(y,x)=1.
    for r in (1, 2, 3):
        d = distances(2, [(0, 1)])
        dr = cap(d, r)
        A = (0,)

        def trace(w, A=A, r=r, d=d):
            return frozenset((a, i) for a in A for i in range(1, r + 1) if d[w][a] <= i)

        need(trace(0) == trace(1), "K_2 collision not reproduced")
        need(dr[0][0] == 0 and dr[1][0] == 1, "K_2 capped distances wrong")
        cases += 1
    # (ii)+(iii) For all small graphs, all nonempty A, r in {1,2}:
    #   - the auxiliary set A x {1..r} is non-empty;
    #   - for every w notin A the trace on A x {1..r} recovers each d_r(w,a)
    #     exactly (first occupied level, empty column = r+1);
    #   - distinct capped-distance profiles of w notin A give distinct traces;
    #   - total distinct profiles <= (distinct traces from outside) + |A|.
    for n in (2, 3, 4):
        for edges in all_graphs(n):
            d = distances(n, edges)
            for r in (1, 2):
                dr = cap(d, r)
                for A in nonempty_subsets(n):
                    A_set = set(A)
                    need(len(A) * r > 0, "empty auxiliary set")

                    def trace(w, A=A, r=r, d=d):
                        return frozenset(
                            (a, i) for a in A for i in range(1, r + 1) if d[w][a] <= i)

                    outside = [w for w in range(n) if w not in A_set]
                    # (iii) trace recovers every capped distance for w notin A
                    for w in outside:
                        t = trace(w)
                        for a in A:
                            rec = r + 1
                            for i in range(1, r + 1):
                                if (a, i) in t:
                                    rec = i
                                    break
                            need(rec == dr[w][a], "trace does not recover d_r")
                        cases += 1
                    # (ii) injectivity: profile -> trace is injective on w notin A
                    profile_to_trace = {}
                    for w in outside:
                        p = tuple(dr[w][a] for a in A)
                        t = trace(w)
                        if p in profile_to_trace:
                            need(profile_to_trace[p] == t, "profile maps to two traces")
                        profile_to_trace[p] = t
                    need(len(set(profile_to_trace.values())) == len(profile_to_trace),
                         "trace not injective for w notin A")
                    # corrected bound: all profiles <= outside traces + |A|
                    all_profiles = {tuple(dr[w][a] for a in A) for w in range(n)}
                    outside_traces = {trace(w) for w in outside}
                    need(len(all_profiles) <= len(outside_traces) + len(A),
                         "corrected bound (K_0 r + 1)|A| violated")
                    cases += 1
    return cases


def check_binomial_sum():
    """Lemma 7: sum_{s<=S} C(n+s,n) c^(n+s) <= (S+1)(2c)^(n+S)."""
    cases = 0
    for n in range(1, 26):
        for S in range(0, 41):
            for c in (1, 2, 5):
                total = sum(comb(n + s, n) * c ** (n + s) for s in range(S + 1))
                need(total <= (S + 1) * (2 * c) ** (n + S), "binomial sum")
                cases += 1
    return cases


# ---------- Part III: sharpness ----------
def check_subdivision_power():
    """Prop 9: the (ell+1)-st power of the ell-subdivision induces K."""
    cases = 0
    for n in (3, 4):
        for edges in all_graphs(n):
            for ell in (1, 2, 3):
                m, sub = subdivide(n, edges, ell)
                d = distances(m, sub)
                got = [(u, v) for u, v in combinations(range(n), 2) if d[u][v] <= ell + 1]
                need(got == edges, "power does not recover K")
                cases += 1
    return cases


def closure_count(N, ell):
    """Labelled N-vertex induced subgraphs of ell-subdivisions of cliques."""
    m = 2 * N
    total, edges = subdivide(m, list(combinations(range(m), 2)), ell)
    adj = [set() for _ in range(total)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    found = set()
    for S in combinations(range(total), N):
        mat = [(i, j) for i, j in combinations(range(N), 2) if S[j] in adj[S[i]]]
        if tuple(mat) in found:
            continue
        for p in permutations(range(N)):
            found.add(tuple(sorted(tuple(sorted((p[i], p[j]))) for i, j in mat)))
    return found


def intrinsic_subdivision_class(N):
    """Labelled graphs admitting a partition (A; b2, b1, b0) as in Lemma 2."""
    found = set()
    for edges in all_graphs(N):
        nb = [set() for _ in range(N)]
        for u, v in edges:
            nb[u].add(v)
            nb[v].add(u)
        for mask in range(1 << N):
            A = {v for v in range(N) if mask >> v & 1}
            rest = [v for v in range(N) if v not in A]
            if any(nb[v] & A for v in A) or any(nb[v] - A or len(nb[v]) > 2 for v in rest):
                continue
            twos = [frozenset(nb[v]) for v in rest if len(nb[v]) == 2]
            if len(set(twos)) == len(twos):
                found.add(tuple(edges))
                break
    return found


def check_closure():
    """Lemma 2 description of closure(S(K)) agrees with direct generation;
    the encoding bound holds and is non-vacuous; the degree-one (B1) map factor
    is genuinely non-redundant.  Proves: (1) direct generation equals the
    intrinsic description for N <= 4 and len(direct) <= encoded there;
    (2) an explicit collision pair: two distinct class members share the same
    partition (A, B2, B1, B0) and the same phi but differ in the B1-map, so the
    map is not determined by (partition, phi); (3) dropping the a^b1 factor
    changes the encoding count at N = 4 and at N = 6, 7, 8, where the full
    encoding stays strictly below 2^C(N,2).  Does not by itself prove the
    asymptotic speed bound."""
    cases = 0
    for N in (1, 2, 3, 4):
        direct = closure_count(N, 1)
        need(direct == intrinsic_subdivision_class(N), "closure description")
        encoded = 0
        encoded_no_b1 = 0
        for a in range(N + 1):
            for b in range(N - a + 1):
                for b1 in range(N - a - b + 1):
                    ways = comb(N, a) * comb(N - a, b) * comb(N - a - b, b1)
                    encoded += ways * comb(a, 2) ** b * a ** b1
                    encoded_no_b1 += ways * comb(a, 2) ** b
        need(len(direct) <= encoded, "encoding bound")
        cases += len(direct)
        # Degree-1 factor effectiveness at N=4 (at N <= 3 the 0^0 artifacts of
        # empty parts make the comparison inconclusive, so only N=4 is used).
        if N == 4:
            need(encoded_no_b1 < encoded, "degree-1 factor has no effect")
            cases += 1
    # Collision pair: F1 = {(0,2),(0,3)} and F2 = {(0,2),(1,3)} on [4] both lie
    # in the class with partition A = {0,1}, B2 = B0 = empty, B1 = {2,3} and the
    # same (empty) phi, but their B1-maps (2->0,3->0) and (2->0,3->1) differ.
    direct4 = closure_count(4, 1)
    f1 = tuple(sorted([(0, 2), (0, 3)]))
    f2 = tuple(sorted([(0, 2), (1, 3)]))
    need(f1 in direct4 and f2 in direct4, "collision pair not in class")
    need(f1 != f2, "collision pair identical")
    for f in (f1, f2):
        nb = [set() for _ in range(4)]
        for u, w in f:
            nb[u].add(w)
            nb[w].add(u)
        A = {0, 1}
        rest = [x for x in range(4) if x not in A]
        need(all(not (nb[x] & A) for x in A), "collision pair: edges inside A")
        need(all(nb[x] <= A and len(nb[x]) == 1 for x in rest),
             "collision pair: B1 structure")
    cases += 4
    # Non-vacuousness and factor effectiveness at N = 6,7,8 (infeasible
    # partitions b > C(a,2) discarded, contributing 0).
    for N in (6, 7, 8):
        encoded = 0
        encoded_no_b1 = 0
        for a in range(N + 1):
            for b in range(N - a + 1):
                if b > comb(a, 2):
                    continue  # infeasible partition contributes 0
                for b1 in range(N - a - b + 1):
                    ways = comb(N, a) * comb(N - a, b) * comb(N - a - b, b1)
                    encoded += ways * comb(a, 2) ** b * a ** b1
                    encoded_no_b1 += ways * comb(a, 2) ** b
        total = 2 ** comb(N, 2)
        need(encoded < total, "closure encoding bound vacuous at N=%d" % N)
        need(encoded_no_b1 < encoded, "degree-1 factor has no effect at N=%d" % N)
        cases += 2
    return cases


def check_forest_bound():
    """Prop 9: speed <= 2^N (N+1)^(N-1) N^floor(N/ell), non-vacuously."""
    cases = 0
    for ell, top in ((1, 4), (2, 3)):
        for N in range(1, top + 1):
            size = len(closure_count(N, ell))
            need(size <= 2 ** N * (N + 1) ** (N - 1) * N ** (N // ell), "forest bound")
            cases += size
    # Non-vacuousness: for larger N the forest bound is strictly below the
    # total number 2^C(N,2) of labelled graphs on N vertices.
    for ell, N in ((1, 20), (1, 24), (2, 15), (2, 18), (3, 13), (3, 16)):
        bound = 2 ** N * (N + 1) ** (N - 1) * N ** (N // ell)
        total = 2 ** comb(N, 2)
        need(bound < total, "forest bound vacuous at ell=%d N=%d" % (ell, N))
        cases += 1
    return cases


# ---------- Part I: the slow factorial range ----------
def check_first_moment():
    """Lemma 3: P(K embeds in G(n,p)) <= n^a p^b, exactly, for n = 4."""
    n, cases = 4, 0
    hosts = [frozenset(e) for e in all_graphs(n)]
    for a in (2, 3, 4):
        for K in all_graphs(a):
            hits = [0] * 7
            for H in hosts:
                if any(all(tuple(sorted((f[u], f[v]))) in H for u, v in K)
                       for f in permutations(range(n), a)):
                    hits[len(H)] += 1
            for p in (Q(1, 10), Q(1, 4), Q(1, 2), Q(9, 10)):
                prob = sum(h * p ** m * (1 - p) ** (6 - m) for m, h in enumerate(hits))
                need(prob <= n ** a * p ** len(K), "first moment")
                cases += 1
    return cases


def check_case_one():
    """Lemma 4, Case 1: exponent deficit >= c0 N with c0 = 2e(1-e)/(7-3e)."""
    cases = 0
    for k in range(1, 10):
        eps = Q(k, 10)
        tau = eps * (1 - eps) * Q(1, 4)
        c0 = 2 * eps * (1 - eps) * Q(1, 7 - 3 * eps)
        for a in range(1, 13):
            for b in range(0, 41):
                theta = (1 - eps) * b - a
                need(2 * b - theta == (1 + eps) * b + a, "exponent identity")
                if theta > tau * b:
                    continue
                for b1 in range(0, 4):
                    for b0 in range(0, 4):
                        N = a + b + b1 + b0
                        need((1 + eps) * N - (2 * b + b1) >= c0 * N, "case 1 deficit")
                        cases += 1
    return cases


def check_case_two():
    """Lemma 4, Case 2: the b <= C(a,2) feasibility guard (the falling
    factorial vanishes exactly when b > C(a,2), so infeasible partitions
    contribute 0) and the variable part of inequality (4) on dyadic grids:
    a^((1+eps)b+a+b1) * (log2 a)^((1+eps)b) <= 2^(2N) * N^((1+eps)N) with
    eps = p/4, checked at N = 2^j, a = 2^i and at a = 2^(2^h) in exact
    integer (resp. base-2 logarithmic) form.  The constant chain
    gamma, C1, C2, lambda of the manuscript is NOT re-verified here; it
    rests on the written proof."""
    cases = 0
    # Feasibility guard: b > C(a,2) means the falling factorial vanishes.
    for a in range(0, 8):
        for b in range(0, 20):
            falling = 1
            for i in range(b):
                falling *= max(comb(a, 2) - i, 0)
            if b > comb(a, 2):
                need(falling == 0, "feasibility guard: b > C(a,2) must give 0")
            else:
                need(falling > 0, "feasibility guard: b <= C(a,2) must give > 0")
            cases += 1
    # Full chain at powers of two, eps = p/4, fourth power of the inequality.
    for p in (1, 2, 3):
        for j in range(1, 8):
            N = 2 ** j
            for i in range(1, j):
                a = 2 ** i
                for b in range(1, N - a + 1):
                    if b > comb(a, 2):
                        continue  # infeasible: discarded before defining X
                    b1 = N - a - b
                    left = 2 ** (i * ((4 + p) * b + 4 * (a + b1))) * i ** ((4 + p) * b)
                    right = 2 ** (8 * N + j * (4 + p) * N)
                    need(left <= right, "case 2 inequality")
                    cases += 1
    # log a = 2^h is a power of two here, so the base-2 logarithm of the
    # fourth power of the inequality is an inequality between integers
    for p in (1, 2, 3):
        for j in range(2, 65):
            N = 2 ** j
            for h in range(0, 7):
                i = 2 ** h
                if i >= j:
                    break
                a = 2 ** i
                for b in {N - a, (N - a) // 2 + 1, N // 2, 1}:
                    if b > comb(a, 2) or b < 1:
                        continue
                    b1 = N - a - b
                    if b1 < 0:
                        continue
                    left = i * ((4 + p) * b + 4 * (a + b1)) + h * (4 + p) * b
                    need(left <= 4 * 2 * N + j * (4 + p) * N, "case 2 exponents")
                    cases += 1
    return cases


def check_dyadic_sum():
    """Lemma 4, constant C1 at eps = 1/2, tau = 1/16:
    (1+log2 y)^(3/2) y^(-1/32) <= 2^8 for all real y >= 1, i.e. raised to the
    32nd power, (1+log2 y)^48 <= 2^256 * y.  Dyadic points y = 2^j are checked
    exactly; for general real y, with k = floor(log2 y) we have 2^k <= y <
    2^(k+1), so 1+log2 y < k+2 and y >= 2^k, and the target follows from the
    exact integer inequality (k+2)^48 <= 2^(256+k), checked for every k that
    can occur.  Also checks the inclusive boundary and the tail ratio."""
    cases = 0
    # Dyadic points y = 2^j: (1+j)^48 <= 2^(j+256)
    for j in range(0, 2001):
        need((1 + j) ** 48 <= 2 ** (j + 256), "C1 bound dyadic")
        cases += 1
    # General real y >= 1 via k = floor(log2 y): (k+2)^48 <= 2^(256+k)
    for k in range(0, 2001):
        need((k + 2) ** 48 <= 2 ** (256 + k), "C1 bound non-dyadic")
        cases += 1
    # Past the turning point (maximizer j=68; non-dyadic k=67).
    need((1 + 70) ** 48 <= 2 ** (70 + 256), "inclusive boundary j=70")
    need((1 + 71) ** 48 <= 2 ** (71 + 256), "inclusive boundary j=71")
    # Tail ratio: beyond j=70 the ratio of consecutive quotients is <= 1
    need(Q(72, 71) ** 48 <= 2, "tail ratio")
    cases += 3
    return cases


def check_edge_moments():
    """Lemma 5: mean and variance of e(G(4,p)); mean >= p n^2/4 for n >= 2."""
    cases = 0
    for k in range(1, 20):
        p = Q(k, 20)
        weights = [comb(6, m) * p ** m * (1 - p) ** (6 - m) for m in range(7)]
        mean = sum(m * w for m, w in enumerate(weights))
        var = sum((m - mean) ** 2 * w for m, w in enumerate(weights))
        need(mean == 6 * p and var == 6 * p * (1 - p) and var <= mean, "edge moments")
        cases += 1
    for n in range(2, 501):
        need(4 * comb(n, 2) >= n * n, "mean lower bound")
        cases += 1
    return cases


def check_traces():
    """Lemma 5: S(H) has at least e(H) traces on V(H), also after padding."""
    cases = 0
    for n in (3, 4, 5):
        for edges in all_graphs(n):
            m, sub = subdivide(n, edges, 1)
            nb = [set() for _ in range(m)]
            for u, v in sub:
                nb[u].add(v)
                nb[v].add(u)
            for size in range(n, m + 1):
                A = set(range(size))
                need(len({frozenset(x & A) for x in nb}) >= len(edges), "trace count")
                cases += 1
    return cases


def check_upper_distinct():
    """Theorem 1(b): ordered t-tuples from an A-diverse B give distinct graphs."""
    cases = 0
    for edges in all_graphs(5):
        E = set(edges)
        A = (0, 1)
        B, seen = [], set()
        for v in (2, 3, 4):
            trace = tuple((a, v) in E for a in A)
            if trace not in seen:
                seen.add(trace)
                B.append(v)
        for t in range(1, len(B) + 1):
            images = set()
            for tup in permutations(B, t):
                verts = A + tup
                images.add(tuple(tuple(sorted((x, y))) in E for x, y in combinations(verts, 2)))
            falling = factorial(len(B)) // factorial(len(B) - t)
            need(len(images) == falling, "tuples collide")
            cases += 1
    return cases


def check_falling():
    """Theorem 1(b): (x)_t >= (x/2)^t whenever x >= 2t."""
    cases = 0
    for t in range(1, 41):
        for x in range(2 * t, 2 * t + 60):
            falling = factorial(x) // factorial(x - t)
            need(2 ** t * falling >= x ** t, "falling factorial")
            cases += 1
    return cases


def required_min_terms(x):
    """Minimum number of series terms for the exp_bounds tail estimate.

    For 0 <= x <= 3, the tail after `terms` terms of e^x = sum x^k/k! is
    bounded by 2 * term_{terms-1} * x / terms when terms >= 2x (geometric
    series with ratio x/terms <= 1/2).  We also require terms >= 6 so the
    tail factor 2 is valid for all x <= 3.
    """
    x_ceil = -(-x.numerator // x.denominator)  # ceiling of Fraction
    return max(2 * x_ceil, 6)


def exp_bounds(x, terms=None):
    """Rational lower and upper bounds for e^x, 0 <= x <= 3.

    Returns (lower, upper) with lower <= e^x <= upper, both exact Fractions.
    The tail after `terms` terms is bounded by 2 * term_{terms-1} * x / terms
    when terms >= 2x.  Raises Failure if terms < required_min_terms(x).
    """
    if terms is None:
        terms = required_min_terms(x) + 34
    need(terms >= required_min_terms(x),
         "exp_bounds: terms=%d < required_min=%d for x=%s"
         % (terms, required_min_terms(x), x))
    need(0 <= x <= 3, "exp_bounds: x out of range")
    term, total = Q(1), Q(1)
    for k in range(1, terms):
        term = term * x * Q(1, k)
        total += term
    # exact rational tail bound: sum_{k>=terms} x^k/k!
    #   = term * (x/terms + x^2/(terms*(terms+1)) + ...)
    #   <= term * (x/terms) * (1 + x/terms + (x/terms)^2 + ...)
    #   = term * (x/terms) / (1 - x/terms)
    #   <= term * (x/terms) * 2   when x/terms <= 1/2, i.e. terms >= 2x.
    need(terms >= 2 * x, "exp_bounds: terms too small for tail factor 2")
    tail = term * x * Q(1, terms) * Q(2)
    return total, total + tail


def check_constants():
    """Theorem 1(b) and Stirling: e^(2+1/e) < 11, n+nL+1 <= 3nL, N^N <= e^N N!.
    Also verifies exp_bounds term lower bound and exact rational tail."""
    cases = 0
    # exp_bounds rejects insufficient terms cleanly
    rejected = False
    try:
        exp_bounds(Q(1), terms=2)
    except Failure:
        rejected = True
    need(rejected, "exp_bounds accepted terms=2 for x=1")
    cases += 1
    rejected = False
    try:
        exp_bounds(Q(3), terms=3)
    except Failure:
        rejected = True
    need(rejected, "exp_bounds accepted terms=3 for x=3")
    cases += 1
    # exp_bounds exact rational tail: lower <= e^x <= upper, verify at x=1
    lo, hi = exp_bounds(Q(1))
    need(lo < hi, "exp_bounds lower < upper")
    need(lo > 2 and hi < 3, "exp_bounds sanity at x=1")
    cases += 1
    # Verify the exact tail bound: hi - lo == 2 * term_{terms-1} * x / terms
    x = Q(1)
    terms = required_min_terms(x) + 34
    lo, hi = exp_bounds(x, terms)
    term, total = Q(1), Q(1)
    for k in range(1, terms):
        term = term * x * Q(1, k)
        total += term
    expected_tail = term * x * Q(1, terms) * Q(2)
    need(hi - lo == expected_tail, "exp_bounds exact tail")
    need(lo == total, "exp_bounds lower is partial sum")
    cases += 1
    # e^(2+1/e) < 11
    e_low, e_high = exp_bounds(Q(1))
    need(exp_bounds(2 + Q(e_low.denominator, e_low.numerator))[1] < 11, "e^(2+1/e)")
    cases += 1
    for n in range(3, 60):
        for k in range(10, 60):
            L = Q(k, 10)
            need(n + n * L + 1 <= 3 * n * L, "N <= 3 n log n")
            cases += 1
    for N in range(1, 201):
        need(N ** N <= e_low ** N * factorial(N), "Stirling")
        cases += 1
    return cases


# ---------- Part III: fixed-r universality threshold (Prop 10) ----------
def check_fixed_r_threshold():
    """Prop 10: the counting inequality
        C(C(m,2),b) <= sum_{s=0}^{(r-1)b} C^(m+s) ((m+s)!)^(1+delta) / s!
    with b = ceil(m log m).  Verifies the sharp threshold at r=2 (m=31, b=107):
    delta=0 (below 1) fails; delta=1 (at 1) holds.  Then genuine structural
    checks on deletion-minimal realizations: for every graph G on n <= 5
    vertices, every terminal set T with |T| >= 2 and r in {2,3,4} whose power
    graph J = G^(r)[T] has at least one edge, if no nonterminal can be deleted
    while preserving all capped terminal distances (deletion-minimal), then
    (i) essentiality: each nonterminal w has a witness terminal pair (u,v)
    with dist(u,v) <= r whose capped distance increases when w is deleted, and
    w lies on a shortest u-v path;
    (ii) rigidity: for that pair, w is the UNIQUE vertex x with
    dist(u,x) = dist(u,w) and dist(x,v) = dist(u,v) - dist(u,w), so any
    terminal-fixing automorphism fixes w;
    (iii) the nonterminal bound: choosing one shortest path per edge of J,
    the number s of nonterminals on the chosen paths satisfies s <= (r-1)b,
    and the bound is tight in at least one configuration (which also refutes
    any (r-2)b variant)."""
    cases = 0
    # r=2, threshold delta >= 1.  At m=31, b=ceil(31*ln 31)=107:
    m, r, C = 31, 2, 2
    b = 107
    lhs = comb(comb(m, 2), b)
    max_s = (r - 1) * b
    # delta = 0 (below threshold 1): inequality must FAIL
    rhs0 = sum(C ** (m + s) * factorial(m + s) // factorial(s)
               for s in range(max_s + 1))
    need(lhs > rhs0, "r=2 delta=0: inequality should fail (delta < 1/(r-1))")
    cases += 1
    # delta = 1 (at threshold): inequality can HOLD
    rhs1 = sum(C ** (m + s) * factorial(m + s) ** 2 // factorial(s)
               for s in range(max_s + 1))
    need(lhs < rhs1, "r=2 delta=1: inequality should hold (delta >= 1/(r-1))")
    cases += 1
    # Second witness at m=20, b=60, r=2: RHS is monotone in delta.
    m, r, C = 20, 2, 2
    b = 60
    lhs = comb(comb(m, 2), b)
    max_s = (r - 1) * b
    rhs0 = sum(C ** (m + s) * factorial(m + s) // factorial(s)
               for s in range(max_s + 1))
    rhs1 = sum(C ** (m + s) * factorial(m + s) ** 2 // factorial(s)
               for s in range(max_s + 1))
    need(rhs1 > rhs0 > 0, "r=2 m=20: RHS strictly monotone in delta")
    cases += 1
    # Genuine minimal-realization structural checks.
    tight = 0
    for n in (3, 4, 5):
        for edges in all_graphs(n):
            d = distances(n, edges)
            for r in (2, 3, 4):
                dr = cap(d, r)
                for k in range(2, n + 1):
                    for T in combinations(range(n), k):
                        Tset = set(T)
                        jedges = [(u, w) for u, w in combinations(T, 2)
                                  if dr[u][w] <= r]
                        b = len(jedges)
                        if b == 0:
                            continue
                        nonterm = [w for w in range(n) if w not in Tset]
                        witness = {}
                        minimal = True
                        for w in nonterm:
                            keep = [x for x in range(n) if x != w]
                            idx = {x: i for i, x in enumerate(keep)}
                            e2 = [(idx[u], idx[x]) for u, x in edges
                                  if u != w and x != w]
                            d2 = distances(n - 1, e2)
                            brk = None
                            for u, x in combinations(T, 2):
                                if dr[u][x] <= r and d2[idx[u]][idx[x]] > r:
                                    brk = (u, x)
                                    break
                            if brk is None:
                                minimal = False
                                break
                            witness[w] = brk
                        if not minimal:
                            continue
                        cases += 1
                        # (i) essentiality and (ii) rigidity via uniqueness.
                        for w, (u, x) in witness.items():
                            L = d[u][x]
                            i = d[u][w]
                            need(L <= r, "witness pair outside radius")
                            need(i + d[w][x] == L, "nonterminal not on a shortest witness path")
                            uniq = [y for y in range(n)
                                    if d[u][y] == i and d[y][x] == L - i]
                            need(uniq == [w], "rigidity: path position not unique")
                            cases += 1
                        # (iii) nonterminal bound with actually chosen paths.
                        S = set()
                        for u, x in jedges:
                            cur = u
                            path = [u]
                            while cur != x:
                                for y in range(n):
                                    if d[cur][y] == 1 and d[y][x] == d[cur][x] - 1:
                                        cur = y
                                        path.append(y)
                                        break
                            for y in path[1:-1]:
                                if y not in Tset:
                                    S.add(y)
                        s = len(S)
                        need(s <= (r - 1) * b, "minimal realization bound s <= (r-1)b")
                        if s == (r - 1) * b and (r - 1) * b > (r - 2) * b:
                            tight += 1
                        cases += 1
    need(tight >= 1, "no tight nonterminal bound witness")
    cases += 1
    return cases


# ---------- Proposition 9: refined branch count and exact endpoint ----------
def check_branch_split():
    """Prop 9 (repaired): the refined count
        |(S_l)_N| <= 4^N (N+1)^(N-1) max_{1<=a<=N} a^floor((N-a)/l)   (7)
    checked against direct generation for small N, and the elementary split
    proving |(S_l)_N| = O((N!)^(1+1/l)) with M = 108^l:
      (a) (1+1/n)^n <= 3, N^N <= 3^N N!, (N+1)^(N-1) <= 3 N^(N-1);
      (b) prefactor 4^N (N+1)^(N-1) <= (3/N) 12^N N!;
      (c) case a <= N/M: a^(N-a) M^N <= N^N (exact integer form of
          a^floor((N-a)/l) <= (N/M)^(N/l)) and N^N <= 3^(Nl) N!;
      (d) case a > N/M: the exponent drop l*floor((N-a)/l) <= N-floor(N/M)-1
          and its exact integer form a^k N^(floor(N/M)+1) <= N^N;
      (e) closing constants: M = 108^l = 36^l 3^l, 36^K 3^K = 108^K for
          K = M*l, and 3^(1-N)/N <= 1.
    All checks are exact integer arithmetic; the asymptotic tail
    (N >= 108^(Ml)) rests on the written proof."""
    cases = 0
    # (a) elementary facts
    for n in range(1, 201):
        need((n + 1) ** n <= 3 * n ** n, "elementary (1+1/n)^n <= 3")
        cases += 1
    for N in range(1, 401):
        need(N ** N <= 3 ** N * factorial(N), "elementary N^N <= 3^N N!")
        need((N + 1) ** (N - 1) <= 3 * N ** (N - 1), "elementary (N+1)^(N-1) <= 3N^(N-1)")
        cases += 2
    # (b) prefactor (8): N * 4^N * (N+1)^(N-1) <= 3 * 12^N * N!
    for N in range(1, 401):
        need(N * 4 ** N * (N + 1) ** (N - 1) <= 3 * 12 ** N * factorial(N),
             "prefactor bound")
        cases += 1
    # (c) case a <= N/M and the factorial link
    for ell in (1, 2, 3):
        M = 108 ** ell
        for N in range(1, 1201):
            need(N ** N <= 3 ** (N * ell) * factorial(N), "factorial link")
            cases += 1
            if N >= M:
                for a in range(1, N // M + 1):
                    need(a ** (N - a) * M ** N <= N ** N, "branch split case a <= N/M")
                    cases += 1
    # (d) case a > N/M: exponent drop and exact integer form
    for ell in (1, 2, 3):
        M = 108 ** ell
        for N in range(1, 401):
            for a in range(1, N + 1):
                if a * M > N:
                    k = ell * ((N - a) // ell)
                    need(k <= N - (N // M) - 1, "branch split case a > N/M exponent drop")
                    need(a <= N, "branch split case a > N/M base")
                    cases += 1
                    if N <= 60:
                        need(a ** k * N ** (N // M + 1) <= N ** N,
                             "branch split case a > N/M exact form")
                        cases += 1
    # (e) closing constants
    for ell in (1, 2, 3, 4):
        M = 108 ** ell
        need(M == 36 ** ell * 3 ** ell, "closing constant M = 36^l 3^l")
        cases += 1
    for K in (1, 2, 108, 23328):
        need(36 ** K * 3 ** K == 108 ** K, "closing constant 36^K 3^K = 108^K")
        cases += 1
    for N in range(1, 401):
        need(3 <= N * 3 ** N, "case closing factor 3^(1-N)/N <= 1")
        cases += 1
    # (f) small-N direct verification of the refined count (7)
    for ell, N in ((1, 1), (1, 2), (1, 3), (1, 4), (2, 1), (2, 2), (2, 3),
                   (3, 1), (3, 2), (3, 3)):
        size = len(closure_count(N, ell))
        best = max(a ** ((N - a) // ell) for a in range(1, N + 1))
        need(size <= 4 ** N * (N + 1) ** (N - 1) * best, "refined branch count")
        cases += 1
    return cases


# ---------- subprocess result validation rules (B2) ----------
def judge_mutant(kind, check, rc, out_bytes, err_bytes):
    """Strict verdict for one mutant child run; never raises.  Returns
    (result, detail).  KILLED requires consistent failure reporting:
    rc == 1, empty stderr, stdout decoding as strict UTF-8 to a JSON object
    with status == "FAIL", first_failure == check, and the detail channel
    matching the kind ("case count ..." exactly for pinned_count mutants).  Exit 0
    with JSON FAIL, exit 1 with missing status, non-object JSON and invalid
    UTF-8 are rejected as INCONSISTENT or CRASHED, never accepted."""
    try:
        out = out_bytes.decode("utf-8", "strict")
        err = err_bytes.decode("utf-8", "strict")
    except UnicodeDecodeError:
        return ("CRASHED", "invalid UTF-8")
    if err:
        return ("CRASHED", "stderr not empty")
    if rc not in (0, 1):
        return ("CRASHED", "exit %d" % rc)
    try:
        data = json.loads(out)
    except json.JSONDecodeError:
        return ("CRASHED", "invalid JSON")
    if not isinstance(data, dict):
        return ("CRASHED", "JSON not an object")
    status = data.get("status")
    if not isinstance(status, str):
        return ("INCONSISTENT", "missing status")
    if rc == 0:
        if status != "PASS":
            return ("INCONSISTENT", "exit 0 with status %s" % status)
        if not isinstance(data.get("counts"), dict):
            return ("INCONSISTENT", "PASS without counts")
        return ("SURVIVED", "")
    if status != "FAIL":
        return ("INCONSISTENT", "exit 1 with status %s" % status)
    ff = data.get("first_failure")
    detail = data.get("detail")
    if not isinstance(ff, str) or not isinstance(detail, str):
        return ("INCONSISTENT", "missing first_failure or detail")
    if ff != check:
        return ("MISATTRIBUTED", "first_failure %s" % ff)
    by_count = detail.startswith("case count")
    if by_count != (kind == "pinned_count"):
        return ("MISATTRIBUTED", "detail channel mismatch")
    return ("KILLED", detail)


def check_subprocess_rules():
    """B2: every synthetic subprocess edge case is rejected cleanly by
    judge_mutant with zero uncaught exceptions: invalid UTF-8, invalid JSON,
    JSON null, JSON array, missing status, exit 0 with JSON FAIL, exit 1
    with missing status, bad exit codes, nonempty stderr, wrong failure
    name, wrong detail channel, plus positive controls (legitimate KILLED
    for semantic and pinned_count mutants and legitimate SURVIVED)."""
    cases = 0

    def expect(kind, check, rc, out, err, want):
        nonlocal cases
        got, _detail = judge_mutant(kind, check, rc, out, err)
        need(got == want, "subprocess rule: expected %s, got %s" % (want, got))
        cases += 1

    J = json.dumps
    fail = J({"status": "FAIL", "first_failure": "decode", "detail": "boom"}).encode()
    count_fail = J({"status": "FAIL", "first_failure": "decode",
                    "detail": "case count 5, pinned 4"}).encode()
    # invalid UTF-8 in stdout and in stderr
    expect("semantic", "decode", 1, b"\xff\xfe", b"", "CRASHED")
    expect("semantic", "decode", 1, fail, b"\xff", "CRASHED")
    # invalid JSON syntax, JSON null, JSON array
    expect("semantic", "decode", 1, b"{not json", b"", "CRASHED")
    expect("semantic", "decode", 1, b"null", b"", "CRASHED")
    expect("semantic", "decode", 1, b"[1, 2]", b"", "CRASHED")
    # exit 1 with missing status (matching failure name present)
    expect("semantic", "decode", 1,
           J({"first_failure": "decode", "detail": "boom"}).encode(), b"", "INCONSISTENT")
    # exit 0 with matching JSON FAIL
    expect("semantic", "decode", 0, fail, b"", "INCONSISTENT")
    # exit 1 with status PASS
    expect("semantic", "decode", 1, J({"status": "PASS", "counts": {}}).encode(), b"",
           "INCONSISTENT")
    # bad exit code, nonempty stderr
    expect("semantic", "decode", 2, fail, b"", "CRASHED")
    expect("semantic", "decode", 1, fail, b"warning", "CRASHED")
    # wrong failure name, wrong detail channel
    expect("semantic", "decode", 1,
           J({"status": "FAIL", "first_failure": "relabel", "detail": "boom"}).encode(),
           b"", "MISATTRIBUTED")
    expect("pinned_count", "decode", 1, fail, b"", "MISATTRIBUTED")
    expect("semantic", "decode", 1, count_fail, b"", "MISATTRIBUTED")
    # FAIL with missing first_failure
    expect("semantic", "decode", 1, J({"status": "FAIL", "detail": "boom"}).encode(),
           b"", "INCONSISTENT")
    # positive controls: legitimate KILLED (semantic and pin) and SURVIVED
    expect("semantic", "decode", 1, fail, b"", "KILLED")
    expect("pinned_count", "decode", 1, count_fail, b"", "KILLED")
    expect("semantic", "decode", 0, J({"status": "PASS", "counts": {"decode": 1}}).encode(),
           b"", "SURVIVED")
    # exit 0 with PASS but no counts object
    expect("semantic", "decode", 0, J({"status": "PASS"}).encode(), b"", "INCONSISTENT")
    return cases


CHECKS = [
    ("decode", check_decode),
    ("relabel", check_relabel),
    ("partitions", check_partitions),
    ("auxiliary", check_auxiliary),
    ("binomial_sum", check_binomial_sum),
    ("subdivision_power", check_subdivision_power),
    ("closure", check_closure),
    ("forest_bound", check_forest_bound),
    ("first_moment", check_first_moment),
    ("case_one", check_case_one),
    ("case_two", check_case_two),
    ("dyadic_sum", check_dyadic_sum),
    ("edge_moments", check_edge_moments),
    ("traces", check_traces),
    ("upper_distinct", check_upper_distinct),
    ("falling", check_falling),
    ("constants", check_constants),
    ("fixed_r_threshold", check_fixed_r_threshold),
    ("branch_split", check_branch_split),
    ("subprocess_rules", check_subprocess_rules),
]

PINNED = {
    "decode": 167008,
    "relabel": 2048,
    "partitions": 1830,
    "auxiliary": 5783,
    "binomial_sum": 3075,
    "subdivision_power": 216,
    "closure": 59,
    "forest_bound": 64,
    "first_moment": 296,
    "case_one": 32608,
    "case_two": 3091,
    "dyadic_sum": 4005,
    "edge_moments": 518,
    "traces": 6420,
    "upper_distinct": 2368,
    "falling": 2400,
    "constants": 3055,
    "fixed_r_threshold": 21943,
    "branch_split": 257036,
    "subprocess_rules": 18,
}


def run():
    names = [name for name, _ in CHECKS]
    if names != list(PINNED) or len(set(names)) != len(names):
        return {"status": "FAIL", "first_failure": "manifest", "detail": "manifest", "counts": {}}
    counts = {}
    for name, fn in CHECKS:
        try:
            got = fn()
            need(got == PINNED[name], "case count %d, pinned %d" % (got, PINNED[name]))
        except Failure as exc:
            return {"status": "FAIL", "first_failure": name, "detail": str(exc), "counts": counts}
        counts[name] = got
    return {"status": "PASS", "first_failure": None, "detail": "", "counts": counts,
            "checks": len(counts), "cases": sum(counts.values())}


def main(argv):
    if argv not in ([], ["--json"]):
        sys.stdout.write("usage: verify_szz_powers.py [--json]\n")
        return 2
    result = run()
    if argv:
        sys.stdout.write(json.dumps(result, sort_keys=True, indent=1) + "\n")
    else:
        for name, count in result["counts"].items():
            sys.stdout.write("PASS %-18s %d\n" % (name, count))
        if result["status"] == "PASS":
            sys.stdout.write("ALL PASS: %d checks, %d cases\n" % (result["checks"], result["cases"]))
        else:
            sys.stdout.write("FAIL %s: %s\n" % (result["first_failure"], result["detail"]))
    return 0 if result["status"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
