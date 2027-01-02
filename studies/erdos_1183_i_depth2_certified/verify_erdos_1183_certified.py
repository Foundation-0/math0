#!/usr/bin/env python3
"""Independent integer/rational audit of the Erdos-Ulam 1183(i) depth-2 repaired proof. Python standard library only.

No file input. The two searches use different orders, cutoffs and transitions.
The finite checks complement the mathematical proof in the audit report.
Bits are indexed by rank from the least significant end.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import combinations, product
import json


def require(ok, *details):
    if not ok:
        raise ArithmeticError(details)


def letters(s):
    require(s and set(s) <= {"0", "1"}, s)
    return int(s[::-1], 2)


def show(w, n):
    return format(w, f"0{n+1}b")[::-1]


def translate(s):
    return s // (s & -s) if s else 0


# Method I. A full-span model is either an ordinal sum across an interior
# allowed rank or has an extension by proper downsets in order of availability.
# Cache exactly min(optimum, population + 6), with no variable cap or lb cache.
@cache
def interval(s):
    size = s.bit_count()
    if size <= 2:
        return size
    require(s & 1, "untranslated support", s)
    ceiling = size + 6
    high = s.bit_length() - 1
    best = size
    interior = s ^ 1 ^ (1 << high)
    while interior:
        b = interior & -interior
        interior -= b
        left = interval(s % (b + b))
        right = interval(s // b)
        best = max(best, left + right - 1)
        if best >= ceiling:
            return ceiling

    def extend(t, ids, masses, flag, last):
        nonlocal best
        # Full ideal is always last. Candidate weights must keep every
        # superideal of D at an allowed rank after adding this element.
        positive = (s >> t) ^ 1
        for i, down in enumerate(ids[:-1]):
            when = down.bit_length() + int((down & (down + 1)) == 0)
            if when < last[0]:
                continue
            choices = positive & (s >> masses[i])
            if not choices:
                continue
            supersets = []
            for j, code in enumerate(ids):
                if code & down == down:
                    choices &= s >> masses[j]
                    if not choices:
                        break
                    supersets.append(j)
            while choices:
                b = choices & -choices
                choices -= b
                width = b.bit_length() - 1
                key = (when, width, down)
                if key < last:
                    continue
                top = t + width
                count = len(ids) + len(supersets)
                # A chain above the current top witnesses this lower bound.
                if count + (s >> (top + 1)).bit_count() >= ceiling:
                    return True
                if top == high:
                    best = max(best, count)
                elif extend(top, ids + [flag | ids[j] for j in supersets],
                            masses + [width + masses[j] for j in supersets],
                            2 * flag, key):
                    return True
        return False

    # There are at least two minima in a nontrivial indecomposable.
    for a in range(1, high // 2 + 1):
        if s & (1 << a) and extend(a, [0, 1], [0, a], 2, (1, a, 0)):
            return ceiling
    return best


def pair(w, n):
    return interval(translate(((2 << n) - 1) ^ w)), interval(translate(w))


# Method II. All linear extensions chosen greedily by (block size, predecessor
# set), with no decomposition, proper-downset rule or height restriction.
# If limit is None, finish the entire search and give an optimal model.
def enumerate_models(s, limit=None):
    if not s:
        return 0, ()
    bottom = (s & -s).bit_length() - 1
    end = s.bit_length() - 1
    best = 0
    model = ()

    def grow(rank, family, order):
        nonlocal best, model
        if rank == end:
            if len(family) > best:
                best, model = len(family), order
            return limit is not None and best >= limit
        # A future candidate with predecessor set D was available for every
        # earlier choice strictly after the last member of D was inserted.
        suffix = [(0, 0)]
        for key in reversed(order):
            suffix.append(max(key, suffix[-1]))
        k = len(order)
        free = 1 << k
        for nxt in range(rank + 1, end + 1):
            if not (s >> nxt) & 1:
                continue
            step = nxt - rank
            valid = s >> step
            for base, oldrank in family:
                key = (step, base)
                if key < suffix[k - base.bit_length()] or not (valid >> oldrank) & 1:
                    continue
                additions = []
                for code, r in family:
                    if not base & ~code:
                        if not (valid >> r) & 1:
                            break
                        additions.append((free + code, r + step))
                else:
                    if grow(nxt, family + additions, order + (key,)):
                        return True
        return False

    grow(bottom, [(0, bottom)], ())
    require(best >= s.bit_count(), "lost chain", s)
    return best, model


def realize(s):
    """Independently list all ideals of the model, then test actual set operations."""
    optimum, model = enumerate_models(s)
    if not s:
        return 0, []
    a = (s & -s).bit_length() - 1
    blocks = []
    offset = a
    for i, (weight, below) in enumerate(model):
        require(weight > 0 and 0 <= below < 1 << i, "bad block")
        for j in range(i):
            if (below >> j) & 1:
                require(not model[j][1] & ~below, "transitivity")
        blocks.append(((1 << weight) - 1) << offset)
        offset += weight
    require(offset == s.bit_length() - 1, "span")
    lattice = set()
    for sub in range(1 << len(model)):
        if all(not ((sub >> j) & 1) or not (d & ~sub)
               for j, (_, d) in enumerate(model)):
            member = (1 << a) - 1 + sum(b for j, b in enumerate(blocks) if (sub >> j) & 1)
            require((s >> member.bit_count()) & 1, "wrong color", member)
            lattice.add(member)
    require(len(lattice) == optimum and all(
        x | y in lattice and x & y in lattice for x, y in combinations(lattice, 2)
    ), "family", s)
    return optimum, [a, model]


def literal_boolean():
    # No posets here. Try every family in B_4, including the empty family.
    table = [0] * 32
    for f in range(1 << 16):
        members = [x for x in range(16) if f & (1 << x)]
        if all((f >> (x | y)) & (f >> (x & y)) & 1 for x, y in combinations(members, 2)):
            support = sum(1 << i for i in {x.bit_count() for x in members})
            table[support] = max(table[support], len(members))
    for s in range(32):
        correct = max(table[t] for t in range(32) if t & ~s == 0)
        require(enumerate_models(s)[0] == correct, "literal", s)
        require(interval(translate(s)) == min(correct, s.bit_count() + 6), "literal DP", s)
    return 1 << 16


def brute(prk, frank):
    # Every word of every length 1..17, no prefix pruning or color quotient.
    # Exact until the color surplus reaches two. Keep actual witnesses, too.
    small = [0] * (1 << 17)
    for s in range(1, len(small)):
        if s & 1:
            cap = s.bit_count() + 2
            small[s] = min(cap, enumerate_models(s, cap)[0])
            require(small[s] == min(cap, interval(s)), "cross-check", s)
        else:
            small[s] = small[s >> 1]
    total = 0
    for n in range(17):
        full = (2 << n) - 1
        p = q = up = uq = full + 1
        for w in range(full + 1):
            left, right = small[full ^ w], small[w]
            p, q = min(p, left + right), min(q, max(left, right))
            if left + right <= n + 2:
                up, uq = min(up, left + right), min(uq, max(left, right))
        require(p == up == prk[n] and q == uq == frank[n], "brute", n, p, q, up, uq)
        total += full + 1
    return total


W29 = "010010111000101101000111010010"
W30 = W29 + "1"
W31 = "00101101000111010010111000101101"
W32 = W31 + "1"


def exhaustive():
    layer = {0: (1, 0)}
    traces = {4: sha256(), 5: sha256()}
    counts = {4: [], 5: []}
    rows, endpoints = [], {}
    chain_counts = []
    for n in range(33):
        if n:
            nxt = {}
            oldfull = (1 << n) - 1
            for prefix in layer:
                for w in (prefix, prefix + (1 << n)):
                    suffix = (w >> 1) ^ (oldfull if (w >> 1) & 1 else 0)
                    if suffix not in layer:
                        continue
                    a, b = pair(w, n)
                    if a + b <= n + 6:
                        nxt[w] = (a, b)
            layer = nxt
        for cap in (4, 5):
            accepted = sorted(w for w, ab in layer.items() if sum(ab) <= n + 1 + cap)
            counts[cap].append(len(accepted))
            if n:
                for w in accepted:
                    a, b = layer[w]
                    traces[cap].update(f"{n} {w} {a} {b}\n".encode("ascii"))
        chain_counts.append(sum(sum(ab) == n + 1 for ab in layer.values()))
        if not layer:
            require(n == 32, "early death", n)
            break
        p = min(map(sum, layer.values()))
        q = min(map(max, layer.values()))
        opt = sorted((show(w, n), a, b) for w, (a, b) in layer.items() if a+b == p)
        chosen = next(x for x in opt if max(x[1:]) == q)
        # A smaller max would have total at most 2(q-1), within our search.
        require(2 * (q - 1) <= n + 6, "unresolved max", n)
        if n in (10, 18, 21, 24, 29, 31):
            endpoints[n] = opt
        rows.append([n, p, q, *chosen])
    require(not layer and counts[5][-4:] == [89, 28, 6, 0], "frontier 5")
    require(counts[4][-8:] == [187, 96, 37, 8, 1, 0, 0, 0], "frontier 4")
    # The following digests compare computed states with a separately logged run.
    # No hash is used to prune, key a search state, or calculate a score.
    digests = {k: v.hexdigest() for k, v in traces.items()}
    require(digests == {
        4: "43785a148f6010c86823692c308ccd00d7a49c9a2263b980c57a8cad5f859b02",
        5: "4984ad37b621019c9e2f22431b30fce352c54bfbadc2a20609d7bb1ab1fee49d"
    }, "original state comparison", digests)
    require(chain_counts[:12] == [1, 2, 3, 5, 7, 10, 12, 13, 12, 6, 2, 0], "706")
    for n in (10, 24):
        x, y = endpoints[n]
        require(x[0] == y[0][::-1] and x[1:] == y[1:], "reversal", n)
    require(len(endpoints[18]) == 4 and all(a == b == 10 for _, a, b in endpoints[18]), "n18")
    require(len(endpoints[21]) == 2 and all(
        a == b == 12 and all(u != v for u, v in zip(w, reversed(w)))
        for w, a, b in endpoints[21]), "n21")
    require(endpoints[29] == [(W29, 18, 16)] and W29 == W29[::-1], "n29")
    a, b = pair(letters(W32), 32)
    require(a+b == 39 and a < W32.count("0")+6 and b < W32.count("1")+6, "n32 upper")
    rows.append([32, a+b, max(a, b), W32, a, b])
    p = [r[1] for r in rows]
    q = [r[2] for r in rows]
    require([i for i in range(1, 33) if p[i] != p[i-1]+1] == [11, 19, 22, 25, 30, 32]
            and p[0] == 1 and p[-4:] == [34, 36, 37, 39], "jumps")
    require([n for n in range(33) if 2*q[n] - p[n] not in (0, 1)] == [29]
            and q[-4:] == [18, 18, 19, 20], "break")
    return dict(frontiers=counts, states_sha256=digests, endpoints=endpoints,
                n_prk_frank_word_v0_v1=rows, brute_words=brute(p, q)), p


def direct_pair(w):
    s = letters(w)
    return [realize(((1 << len(w))-1) ^ s), realize(s)]


def examples():
    tm = "".join(str(i.bit_count() % 2) for i in range(21))
    rs = "".join(str((i & (i // 2)).bit_count() % 2) for i in range(21))
    models = {}
    for w, target in ((W29, (18, 16)), (W30, (18, 18)), (W31, (19, 18)),
                      (W32, (19, 20)), (tm, (66, 12)), (rs, (24, 8)),
                      ("0010110011101001100", (10, 10))):
        data = direct_pair(w)
        actual = tuple(t[0] for t in data)
        require(actual == target, "direct", w, actual)
        capped = tuple(min(v, w.count(str(i)) + 6) for i, v in enumerate(actual))
        require(pair(letters(w), len(w) - 1) == capped, "capped witness", w)
        models[w] = data
    require(sum(v for v, _ in direct_pair("00011001011100101100")) == 22, "706 n19")
    require(all(tm[i] == "0" for i in range(0, 19, 3)), "seven ranks")
    cube = {sum(3 << (2*j) for j in range(10) if t & (1 << j)) for t in range(1024)}
    require(len(cube) == 1024 and all(x.bit_count() % 2 == 0 for x in cube), "period two")
    ranks = {0, 2, 5, 7, 9, 12, 14}
    s = sum(1 << r for r in ranks)
    mixed = Counter(a+b for a in (0, 2, 7) for b in (0, 5, 7))
    require(set(mixed) == ranks and mixed[7] == 3 and sum(mixed.values()) == 9
            and realize(s)[0] == interval(s) == 9, "two chains")

    def pure(a, sub, least, ways):
        best = ways + sum(x < a or x > a + max(sub) for x in ranks)
        for d in range(least, 15 - a - max(sub)):
            expanded = sub | {r+d for r in sub}
            if all(a+r in ranks for r in expanded):
                best = max(best, pure(a, expanded, d, 2*ways))
        return best

    require(max(pure(a, {0}, 1, 1) for a in ranks) == 8, "pure antichain")
    require(realize(14)[0] == interval(translate(14)) == 4 and 14 & 1 == 0, "offset")
    return models


def growth(p):
    # W30 has total surplus 5. Thus all its subinterval values are uncensored.
    def points(i, j):
        w = W30[i:j+1]
        a, b = pair(letters(w), j-i)
        require(a+b < len(w)+6, "censored interval", w)
        return a+b
    pref = [points(0, i) for i in range(31)]
    require(min(y-x for x, y in zip(pref, pref[1:])) == 1, "increments")
    count = 0
    for i in range(31):
        for j in range(i, 31):
            require(points(i, j) <= 1 + pref[j] - pref[i], "Prop 7", i, j)
            count += 1
    require(count == 496, "interval count")
    gaps, shared = {}, {}
    for n in range(1, 33):
        disjoint = max(p[k] + p[n-1-k] for k in range(n))
        require(p[n] >= disjoint, "disjoint", n)
        if n > 1:
            overlap = max(p[k] + p[n-k] - 1 for k in range(1, n))
            require(p[n] >= overlap, "shared", n)
            if p[n] > p[n-1]+1:
                gaps[n], shared[n] = p[n]-disjoint, p[n]-overlap
    require(set(gaps.values()) == {1}, "gap", gaps)
    # Close the known table under arbitrary repeated concatenations.
    d, h = p[:20], p[:20]
    for n in range(20, 31):
        d.append(max(d[i]+d[n-1-i] for i in range(n)))
        h.append(max(h[i]+h[n-i]-1 for i in range(1, n)))
    require((d[-1], h[-1]) == (33, 34), "706 closure")
    g = max(Q(v, i+1) for i, v in enumerate(p))
    u = max(Q(p[i]-1, i) for i in range(1, 33))
    require(g == Q(13, 11) and u == Q(19, 16), "Gamma")
    return dict(intervals=count, prefix=pref, jump_gaps=gaps, overlap_gaps=shared,
                disjoint_706=d[-1], shared_706=h[-1], gamma_ratio=str(g), gamma_shared=str(u))


# Arithmetic for the proof. Upper tails use the geometric series
# dominating all homogeneous terms in the product expansion.
def partial(bound, depth, factor=4):
    out = Q(1)
    for i in range(depth):
        out *= 1 + Q(bound, factor**i)
    return out


def enclose(bound, depth=24, factor=4):
    lo = partial(bound, depth, factor)
    tail = Q(bound, (factor-1) * factor**(depth-1))
    require(0 <= tail < 1 and factor > 1, "tail")
    return lo, lo / (1-tail)


def upper(x, digits=6):
    scale = 10**digits
    a, b = divmod(-(-x * scale // 1), scale)
    return f"{a}.{b:0{digits}d}"


def totals(edges, weights, rates, stops, cap):
    # Reverse evaluation, with optional branching, nonunit row sums and
    # shared descendants. Return subtotals per vertex for seven payments.
    h, local = {}, {}
    for v in reversed(range(len(edges))):
        row = edges[v]
        n, r = weights[v], rates[v]
        require(n >= 0 and 0 <= r <= Q(1, 2) and (not row or v not in stops), "node")
        require(all(u > v and a > 0 and rates[u] >= 4*r for u, a in row), "edge")
        d = h[v] = 1+max((h[u] for u, _ in row), default=-1)
        require(not row or r * 4**(d-1) <= cap, "height")
        af = sum(a*weights[u] for u, a in row)
        ongoing = sum(a*weights[u] for u, a in row if u not in stops)
        require(af <= (1+r)*n, "growth")
        terminal = n if v in stops else 0
        live = n - terminal
        pi = terminal + r * live
        # Saturate (7) locally, first with zero terminal expense, then without.
        u0 = (1+r)*live - ongoing
        pay = [terminal, r*n if row else 0, pi, 2*r*live+terminal,
               u0+pi, u0+pi+terminal, r*live]
        p = partial(cap, d)
        bounds = [p*n, (p-1)*n, (2*p-1)*n, (3*p-2)*n, live+(3*p-2)*n,
                  live+2*(2*p-1)*n]
        local[v] = [x + sum(a*local[u][i] for u, a in row) for i, x in enumerate(pay)]
        require(all(x <= y for x, y in zip(local[v], bounds)), "potential", v)
    return local[0]


def graph_checks():
    z, band = Q(1, 8), Q(1, 4096)
    checked = 0
    for cap in (z, band):
        # Every ordered four-vertex edge pattern and every terminal labeling of sinks.
        for flags in product(range(2), repeat=6):
            arcs = [[] for _ in range(4)]
            for (i, j), include in zip(combinations(range(4), 2), flags):
                if include:
                    arcs[i].append(j)
            sinks = [i for i, row in enumerate(arcs) if not row]
            ht = {}
            for i in reversed(range(4)):
                ht[i] = 1 + max((ht[j] for j in arcs[i]), default=-1)
            for bits in range(1 << len(sinks)):
                stops = {i for k, i in enumerate(sinks) if bits >> k & 1}
                for mode in range(3):
                    n = [Q(2**(3-i)) if mode != 2 else Q(0) for i in range(4)]
                    r = [Q(0) if mode == 1 else cap / 4**(ht[i]-1)
                         if arcs[i] else Q(1, 2) for i in range(4)]
                    e = [[(j, (1+r[i])*2**(j-i)/len(row)) for j in row] for i, row in enumerate(arcs)]
                    totals(e, n, r, stops, cap)
                    checked += 1
    half = Q(1, 2)
    diamond = [[(1, half), (2, half)], [(2, half), (3, half)],
               [(3, half), (4, half)], [(4, Q(1))], []]
    r = [half / 4**i for i in reversed(range(5))]
    f = [Q(1)] * 5
    for i in reversed(range(4)):
        f[i] = sum(a*f[j] for j, a in diamond[i]) / (1+r[i])
    require(totals(diamond, f, r, {4}, z)[2]/f[0] == Q(10772393, 8882176), "diamond")
    # Path with decreasing integral lengths. Realize the crossing releases
    # by two charge families, one threshold per edge in each family.
    for cap, d in ((z, 12), (z, 6), (band, 8), (Q(1, 10**6), 1)):
        p = partial(cap, d)
        n = [Q(1 << j) for j in reversed(range(d+1))]
        r = [cap / 4**j for j in reversed(range(d))] + [half]
        e = [[(i+1, 2*(1+r[i]))] for i in range(d)] + [[]]
        a, b, c, m, u, inflated, _ = [x/n[0] for x in totals(e, n, r, {d}, cap)]
        require((a,b,c,m,u,inflated) == (p,p-1,2*p-1,3*p-2,3*p-1,4*p-1), "path", d)
        visits, tx = Q(1), Q(0)
        for i in range(d):
            mult = e[i][0][1]
            bill = r[i]*n[i]/mult
            require(n[i+1] < n[i] <= n[0] and mult*bill == r[i]*n[i], "crossing")
            visits *= mult
            tx += 2*visits*bill
        require(tx == 2*(p-1)*n[0] and inflated-u == p, "T04")
        if d == 12:
            require(Q("1.34453") < c < Q(7,5), "T01")
        if d == 1:
            require(u == 2+3*cap > 2, "abstract floor")
    trap = totals([[(1, Q(1))], []], [Q(1), Q(9,8)], [z, half], set(), z)
    require(trap[6] == Q(11,16) > enclose(z)[1]-1 and trap[4] == Q(19,8), "T03")
    require(totals([[]], [1], [half], set(), z)[4] == 2, "isolated open")
    require(totals([[]], [1], [0], {0}, band)[4] == 1, "isolated terminal")
    return checked


def cut_test():
    # Exhaust all nonnegative integer price vectors of mass <= length
    # in these dimensions. Include the boundary j = length - prefix_size.
    trials = 0
    for length, m in ((2, 1), (4, 2), (6, 2), (6, 3), (8, 4)):
        slope = Q(length, length-m)
        # Place length balls into length+1 boxes with unused mass last.
        for bars in combinations(range(2*length), length):
            residual = [0] + [b+1-(i+1)*(1+slope) for i, b in enumerate(bars)]
            j = max(range(length+1), key=residual.__getitem__)
            require(j <= length-m and all(residual[j+i] <= residual[j]
                                          for i in range(m+1)), "prefix")
            trials += 1
    for L in (1, 30, 4096):
        for N in (0, L-1, L, 4200):
            s = sum(Q(30, j*(j+1)) for j in range(L, N+2))
            require(s == max(0, Q(30,L)-Q(30,N+2)) and s < Q(30,L), "telescope")
    require(30-Q(30,4202) > Q(299,10) and Q(30,4096)-Q(30,4202) < Q(30,4096), "T05")
    return trials


def ladder():
    z, band = Q(1,8), Q(1,4096)
    low, high = enclose(z)
    lb, hb = enclose(band)
    for alpha, old in ((4, Q(7,5)), (3, Q(5,3)), (2, Q(3))):
        a, b = enclose(Q(1, 2*alpha), 32, alpha)
        require(2*a-1 <= 2*b-1 < old, "old affine bound", alpha)
    require(Q(9,8)**10 > 3 and Q(5,2)*Q(4,5)**2 >= 1 > Q(5,2)*Q(4,5)**5, "T02")
    require(5+2*128 == 261 and Q(19,5)+Q(7,5)*31 == Q(236,5)
            and Q(19,5)+Q(7,5)*32 == Q(243,5), "baseline")
    small = 1 + Q(30,4096)
    finite = small * Q(1024,1023)
    require(finite == Q(2063,2046), "finite cut")

    def rows(g, h):
        def prop(p, price, zero, local, scaled):
            pi = 2*p-1
            crossing = 2*(p-1) if zero else 2*pi
            mass = 3*p-1 if zero else 1+2*pi
            cost = price*(p if local else pi)
            return (crossing + (cost if scaled else 0), mass + (0 if scaled else cost))
        return {
            "T0_abstract": (Q(4), 1+33*(2*g-1)),
            "T0_crossing": prop(g, 31, False, False, False),
            "T1a": prop(g, 31, True, False, False),
            "T1b": prop(g, 31, True, True, False),
            "T2": prop(h, 31, True, True, False),
            "T3a": prop(h, 2, True, True, False),
            "T3b_fin": prop(h, finite, True, True, False),
            "T3b": prop(h, small, True, True, False),
            "T4a": prop(g, 31, True, True, True),
            "T4b": prop(h, 31, True, True, True),
            "T4c": prop(h, small, True, True, True)
        }

    bounds = rows(high, hb)
    table = {k: (upper(a), upper(b)) for k, (a,b) in bounds.items()}
    require(table == {k: (upper(a), upper(b)) for k,(a,b) in rows(low, lb).items()},
            "ambiguous rounding")
    require([int(b.replace(".", "")) for _, b in table.values()] ==
            [45369583, 45369583, 44197317, 38857058, 33011069, 4001628, 3009614,
             3008629, 2516800, 2000977, 2000977], "slopes")
    require([int(a.replace(".", "")) for a, _ in table.values()] ==
            [4000000, 2689066, 344533, 344533, 652, 652, 652, 652, 36684792, 31010743, 1008304],
            "additive")
    require(34*lb-1 > Q("33.01") and (3+finite)*lb-1 > Q("3.009"), "rounding traps")
    require(bounds["T2"][1] > 10*bounds["T3b"][1], "tier gap")
    # One isolated root, K=0, n=1, X=S=4. The abstract additive reduction fails.
    require(4 > bounds["T0_crossing"][0], "abstract T0")
    # All singleton certificates with g=15 on a monochromatic finite word.
    L = 4096
    N = L + 16
    K = (1 << L) + 1
    score = 1 << N
    require(5*K*(N+1) < score <= 16*K*(N+1) and score > (K+15)*(N+1),
            "insufficient displayed stop")
    # The actual profile is more restrictive than the generic band.
    cap = Q(1, (64*144)**2)
    p = 1/(1-Q(4,3)*cap)
    inv = Q(1, 2**144)
    split = p + inv*(2*p-1)
    require(2*(p-1)+31*inv*p < Q("0.000000032")
            and 3*p-1+31*inv*p < Q("2.000000048")
            and split < Q("1.000000016"), "profile and split rates")
    return dict(additive_and_K_upper=table,
                product_intervals=[[str(x) for x in pair_] for pair_ in ((low, high), (lb, hb))],
                profile_split_upper=[upper(2*(p-1)+31*inv*p, 9), upper(split, 9)],
                graph_cases=graph_checks(), cut_cases=cut_test())


def main():
    result = {"constants": ladder(), "literal_families": literal_boolean()}
    result["words"], p = exhaustive()
    result["models"] = examples()
    result["growth"] = growth(p)
    result["finite_checks"] = "PASS"
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
