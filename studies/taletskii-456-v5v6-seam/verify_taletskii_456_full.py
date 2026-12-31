#!/usr/bin/env python3
"""Exact surplus bound for all finite graphs with degrees 4, 5, 6 and no K6 component.

Edges between degrees five and six are allowed without restriction. Integers and
fractions only. PROOF_V5V6_CLOSURE.md explains the reduction to these checks.
"""

from collections import defaultdict
from fractions import Fraction as Q
from functools import cache, partial
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, lcm, prod
from multiprocessing import cpu_count, get_context
from multiprocessing.connection import wait
from operator import mul
from pathlib import Path
import json


LIMIT = Q(17319194, 10**8)
LOG_LOWER = sum(Q(1, 2 * (2 * j + 1) * 3 ** (2 * j + 1)) for j in range(8))
SIX_INDIRECT = 6  # thousandths per low--low--six path
SIX_TOLL = Q(11, 1000)  # per low--six edge, after integration


def check(truth, why):
    if not truth:
        raise RuntimeError(why)


def adjacency(n, edges):
    a = [0] * n
    for u, v in edges:
        check(0 <= u < n and 0 <= v < n and u != v and not (a[u] >> v & 1), "bad edge")
        a[u] |= 1 << v
        a[v] |= 1 << u
    return tuple(a)


def graphs(n):
    edges = list(combinations(range(n), 2))
    seen = set()
    for mask in range(1 << len(edges)):
        if mask in seen:
            continue
        a = adjacency(n, (e for i, e in enumerate(edges) if mask >> i & 1))
        for p in permutations(range(n)):
            seen.add(sum(1 << j for j, (u, v) in enumerate(edges) if a[p[u]] >> p[v] & 1))
        yield a


def parts(indices):
    if not indices:
        yield ()
        return
    x = 1 << indices[0]
    for tail in parts(indices[1:]):
        yield (x,) + tail
        for i, y in enumerate(tail):
            yield tail[:i] + (x | y,) + tail[i + 1 :]


def exterior(a, vertices):
    for st in product(*[(0,) if a[i].bit_count() == 5 else (0, 1, 2) for i in vertices]):
        ext = [0] * len(a)
        for i, v in zip(vertices, st):
            ext[i] = v
        for partition in parts([i for i in vertices if ext[i] == 1]):
            group = [next((m for m in partition if m >> i & 1), 0) for i in range(len(a))]
            yield ext, group


def samples(a, ext, group, banned):
    """Local weights and full states conditional on the outside sample."""
    for mask in range(1 << len(a)):
        if mask & banned:
            continue
        used = [i for i in range(len(a)) if mask >> i & 1]
        if any((mask & group[i]).bit_count() > 1 for i in used):
            continue
        degree = [(b & mask).bit_count() + x for b, x in zip(a, ext)]
        if any(degree[i] > 1 for i in used):
            continue
        power = sum(degree[i] + ext[i] for i in used) // 2
        states = []
        for i, b in enumerate(a):
            if mask >> i & 1:
                state = degree[i]
            elif degree[i] == 0:
                state = 2
            elif degree[i] > 1:
                state = 4
            elif b & mask:
                state = 3 + degree[(b & mask).bit_length() - 1]
            else:
                state = 3 + int(bool(group[i] & mask))
            states.append(state)
        yield power, states


def put(row, name, power, value):
    check(0 <= power <= 5, "unexpected degree or inexact division by mu")
    row[name, power] += value


def edge(row, label, d, s, t):
    i = {(0, 4): 0, (1, 4): 1, (2, 3): 2}.get((min(s, t), max(s, t)))
    if i is not None:
        put(row, "E" + label + str(i), d - int(i == 1), 1 if s < t else -1)


def local(a, ext, group, banned, roots, cuts, category):
    row = defaultdict(int)
    for d, st in samples(a, ext, group, banned):
        put(row, category, d, 2 * len(roots))
        matched = sum(st[i] == 1 for i in roots)
        if matched:
            put(row, "target", d - 1, -matched)
        for i, j, label in cuts:
            edge(row, label, d, st[i], st[j])
    return row


def normal():
    for n in range(6):
        for h in graphs(n):
            if any(all(h[i] >> j & 1 for i, j in combinations(c, 2)) for c in combinations(range(n), 4)):
                continue
            a = tuple(b | 1 << n for b in h) + ((1 << n) - 1,)
            cat = "Uo%d_%d" % (n, sum(x.bit_count() for x in h) // 2)
            labels = []
            for b in h:
                t = b.bit_count()
                links = sum((v & b).bit_count() for i, v in enumerate(h) if b >> i & 1) // 2
                labels.append("%d%d" % (t, links))
            for ext, group in exterior(a, range(n)):
                q = ext[:n].count(0)
                for blocked in range(1 + int(n < 5)):
                    ext[n] = 2 * blocked
                    cuts = [(n, i, label) for i, label in enumerate(labels) if label[0] != "4"]
                    row = local(a, ext, group, blocked << n, [n], cuts, cat)
                    if n < 5:
                        for j in range(n + 1):
                            put(
                                row,
                                "P" + cat + str(j),
                                0,
                                (5 - n if not blocked else -8) * 2 ** min(j, q),
                            )
                    if cat == "Uo3_3":
                        put(row, "q" + str(q) + str(blocked), 0, 1)
                    yield row
                    # Optional marked triangle: x is adjacent to three vertices of a K5.
                    for tri in combinations(range(n if n > 3 else 0), 3):
                        bits = sum(1 << i for i in tri)
                        if not all(h[i] == bits ^ (1 << i) for i in tri):
                            continue
                        if len({ext[i] for i in tri}) > 1 or (
                            ext[tri[0]] == 1 and any((group[i] & bits) != bits for i in tri)
                        ):
                            continue
                        marked = row.copy()
                        for (name, d), v in row.items():
                            if name.startswith("E21"):
                                put(marked, "EM" + name[-1], d, v)
                            if name == cat:
                                put(marked, "M", d, 3 * v)
                        yield marked


def fans():
    a = adjacency(6, list(combinations(range(5), 2)) + [(i, 5) for i in range(3)])
    for mask in range(8):
        ext = [0] * 3 + [2 * (mask >> i & 1) for i in range(3)]
        yield local(a, ext, [0] * 6, 0, range(6), [], "Ux")


def diamonds():
    # K6 minus one edge. Outside low endpoints are fixed, high endpoints resampled.
    core = list(combinations(range(6), 2))[1:]
    for count in range(3):
        for shared in range(1 + int(count == 2)):
            m = 6 + count - shared
            for joined in range(1 + int(m == 8)):
                edges = core + [(i, 6 + i - shared * i) for i in range(count)]
                a = adjacency(m, edges + [(6, 7)] * joined)
                cuts = [(u, v, "00") for u, v in edges if v >= 6]
                for ext, group in exterior(a, range(6, m)):
                    for low in product((0, 2), repeat=2 - count):
                        ext[count:2] = low
                        yield local(a, ext, group, 0, range(6), cuts, "Ud" + str(count))


def share(h, l, f, b, state):
    return "R%d%d%d%d%s" % (h, l, f, b, state)


def cliques():
    for h in range(6):
        k = 5 - h
        for l in range(k + 1):
            for f in range(h + 1):
                for b in range(h + 1 - f):
                    a = l + f
                    c = comb(a, 2)
                    row = defaultdict(int)
                    put(row, "Uc" + str(h), 0, 10 * (1 + a))
                    put(row, "Uc" + str(h), 1, 10 * (c + b))
                    put(row, "target", 0, -2 * c - b)
                    for state, mult in zip("fbu", (f, b, h - f - b)):
                        if mult:
                            put(row, share(h, l, f, b, state), 0, -mult)
                    if k:
                        put(
                            row,
                            "loss" + str(h),
                            0,
                            2 * (654 * l + 1000 * l * (a - 1) - 852 * (k * a - l)),
                        )
                        put(row, "base" + str(h), 0, -2 * k)
                        for j in range(h + 1):
                            put(row, "Pl%d%d" % (h, j), 0, (9 * l - 8 * k) * comb(f, j))
                    yield row


def port_values(t, l, f, b, e, j):
    """x covers last t+1 slots. State e=1 means x can match an exterior singleton.
    Exactly j other ports lead to that singleton. Other unavailable slots need no labels.
    """
    for use in range(1 + int(e != 2)):
        types = [0] * (l + f) + [1] * (b - use * j) + [2] * (4 - t - l - f - b + use * j)
        types += [0 if not use else 1 + e] * (1 + t)
        for mask in range(32):
            r = mask.bit_count()
            nx = (mask >> (4 - t)).bit_count()
            if r > 2 or (use and nx + e > 1):
                continue
            if any(mask >> i & 1 and types[i] + r > 2 for i in range(5)):
                continue
            solo = r == 1 and types[mask.bit_length() - 1] == 0
            d = use * e + int(r == 2 or (r == 1 and not solo))
            if mask >> 4:
                sv = int(r == 2 or use)
            elif r + use == 0:
                sv = 2
            elif r + use == 1 and (solo or (use and e == 0)):
                sv = 3
            else:
                sv = 4
            if use:
                sx = int(nx + e > 0)
            elif nx + e == 0:
                sx = 2
            elif (nx == 1 and not e and solo) or (
                e == 1 and not nx and not ((mask >> (l + f + b - j)) & ((1 << j) - 1))
            ):
                sx = 3
            else:
                sx = 4
            yield d, sv, sx


def ports():
    for h in range(1, 6):
        for t in range(min(h, 3)):
            for l in range(6 - h):
                for f in range(h - t):
                    for b in range(h - t - f):
                        for e in range(3):
                            for j in range(1 + (b if e == 1 else 0)):
                                row = defaultdict(int)
                                for d, sv, sx in port_values(t, l, f, b, e, j):
                                    edge(row, ("00", "10", "21")[t], d, sv, sx)
                                    if h == 3 and t == 2:
                                        edge(row, "M", d, sv, sx)
                                        put(row, "M", d, -2)
                                put(row, share(h, l, f + t + 1, b, "f"), 0, 1)
                                if e != 2:
                                    put(row, share(h, l, f, b - j + (1 - e) * (t + 1), "bu"[e]), e, 1)
                                # Weighted insertion at x after deleting the whole clique.
                                for i in range(6 - h):
                                    for m in range(h - t):
                                        name = "Pa%d%d%d" % (h, i, m)
                                        w = comb(l, i) * comb(f, m)
                                        if w:
                                            put(row, name, 0, w)
                                            if e != 2:
                                                put(row, name, e, -w * (1 << (4 - t)))
                                yield row


def raw_rows():
    for generator, expected in ((normal, 5606), (diamonds, 20), (fans, 5), (cliques, 126), (ports, 443)):
        types = {tuple(sorted((name, d, v) for (name, d), v in row.items() if v)) for row in generator()}
        check(len(types) == expected, "row coverage " + generator.__name__)
        yield from sorted(types)


@cache
def clique_ratio(mu, g, deleted):
    """Upper bound for restoring g clique vertices incident with a vacant low vertex."""
    if g == 0:
        return Q(1)
    best = Q(0)
    for a in range(1, g + 1):
        for p in range(deleted + 1):
            m = 5 - a - p
            r = 1 + (a + mu * (comb(a, 2) + Q(a * m, 2))) / (1 + Q(m, 2) + mu * Q(comb(m, 2), 4))
            best = max(best, r * clique_ratio(mu, g - a, deleted - p))
    return best


@cache
def low_product(L, pair):
    factors = []
    for t, e, m in L:
        a = max(0, 3 - t - pair)
        # Of the surviving neighbors take the largest vacancy bounds first.
        six = min(m, a)
        five = min(e, a - six)
        factors.append(1 + Q(32, 33) ** six * Q(16, 17) ** five * Q(8, 9) ** (a - six - five))
    # When two are adjacent, delete any third one first, then use at most three choices.
    return max(prod(factors), 3 * max(factors) if len(L) == 3 else 3 if len(L) == 2 else 0)


@cache
def vacancy(mu, g, b, L, kind):
    v = 2**b * clique_ratio(mu, g, int(kind == 2)) * low_product(L, int(kind > 0))
    return v / (1 + v)


def low_worst(mu, price, indirect):
    # Units are thousandths. m=0 throughout L gives the original {4,5} case.
    beta = 852
    ans = [0] * 5
    types = [(t, e, m) for t in range(4) for e in range(4 - t) for m in range(4 - t - e)]
    for s in range(1, 5):
        for g in range(5 - s):
            k = s + g
            for b in range(5 - k):
                for L in combinations_with_replacement(types, 4 - k - b):
                    t_sum = sum(t for t, e, m in L)
                    if t_sum + s > 5:
                        continue
                    x = (
                        b * (price - (3 - k) * indirect)
                        + sum(e * indirect + m * SIX_INDIRECT for t, e, m in L)
                    ) / k
                    check(0 <= x and s * x <= 654, "charge range")

                    def add(kind, neighbors):
                        z = 1000 * vacancy(mu, g, b, neighbors, kind) - beta - x
                        return max(z, z / 2)

                    v = (654 + (s - 1) * (1000 - beta) - s * x) * vacancy(mu, g, b, L, 0) - x
                    v += sum(t * add(1, L[:i] + L[i + 1 :]) for i, (t, e, m) in enumerate(L) if t)
                    for h in range(6 - s - t_sum):
                        z = v + (5 - s - h - t_sum) * add(1, L) + h * add(2, L)
                        ans[h] = max(ans[h], z)
    return tuple(ans)


def deletion_factor(mu, i):
    return max(Q(9, 5), 1 + mu + (1 - mu) * Q(16, 17) ** (3 - i), 1 + Q(16, 17) ** (2 - i))


@cache
def boost(mu, k):
    # In the modified star the three artificial neighbors have activity 4/5.
    z = clique_ratio(mu, k, 0)
    for i in range(3 - k):
        z *= deletion_factor(mu, i)
    return 1 / z


def boost_loss(mu):
    """Loss per incidence of a sixth-degree neighbor in a Q insertion."""
    direct_loss = via_loss = Q(0)
    for k in range(3):
        for j in range(3 - k):
            old = deletion_factor(mu, j)
            direct = 1 + mu + (1 - mu) * Q(32, 33) ** (4 - j)
            direct_loss = max(direct_loss, boost(mu, k) * (1 - old / direct))
            for a in range(1, 3 - j):
                via_low = 1 + Q(16, 17) ** (2 - j - a) * Q(32, 33) ** a
                via_loss = max(via_loss, boost(mu, k) * (1 - old / via_low) / a)
    check(max(direct_loss, via_loss) <= Q(1, 200), "boost loss")
    return direct_loss, via_loss


@cache
def bin_data(i, bins):
    mu = Q(i + 1, bins)
    price = Q(16 if 4 * mu <= 2 else 18 if 4 * mu <= 3 else 20)
    indirect = Q(5, 2)
    worst = low_worst(mu, price, indirect)
    dvals = tuple(-(-z.numerator * 10 // z.denominator) for z in worst)
    check(all(z <= Q(d, 10) for z, d in zip(worst, dvals)), "low rounding")
    return mu, price, indirect, dvals


def labels(raw):
    return sorted({name for row in raw for name, d, v in row if name[0] == "U"})


def auxiliary_checks():
    """Small scalar inequalities used to pass from graphs to local rows."""
    # With the low neighbor deleted, insertion of a clique vertex has
    # odds >= 1/8. In a triangle of Q neighbors allow one more factor 2.
    for size, factor in ((4, 1), (3, 2)):
        for free in range(size + 1):
            for mu in (0, 1):
                z = 1 + free + mu * (comb(free, 2) + size - free)
                check(factor * z <= 8 * (1 + mu * free), "clique insertion")
    for q in range(4):
        check(Q(9, 5) ** q / (2 + q) <= Q(9, 5) ** 3 / 5, "unblocked Q normalization")
    # The exceptional overlap of a restored clique and a Q triangle.
    for mu in (0, 1):
        check(1 + Q(1 + mu, 1) / Q(9, 5) ** 3 <= clique_ratio(Q(mu), 1, 0), "triangle overlap")
    for i in range(16):
        _, price, indirect, _ = bin_data(i, 16)
        for k in range(4):
            direct = price - (3 - k) * indirect if k else 0
            check(direct + (3 - k) * indirect <= price, "ordinary charge")
            check(direct + (3 - k) * SIX_INDIRECT <= price + 3 * (SIX_INDIRECT - indirect), "six charge")


def full_rows(raw, settings):
    mu, price, indirect, ds = settings
    for row in raw:
        special = next((s for s, d, v in row if s[0] == "q"), None)
        if special:
            q, blocked = map(int, special[1:])
            for k, l in combinations_with_replacement(range(4), 2):
                cat = "Uq%d%d" % (k, l)
                tmp = []
                for s, d, v in row:
                    if s[0] == "q":
                        # Two distinct blockers and their joint occurrence, or adjacent blockers.
                        total = boost(mu, k) + boost(mu, l) + max(boost(mu, k), boost(mu, l)) / 8
                        total = min(total, Q(1, 2))
                        z = Q(9, 5) ** q * (-1 if blocked else total)
                        tmp.append(("P" + cat, d, z))
                    else:
                        tmp.append((s.replace("Uo3_3", cat), d, v))
                yield tuple(tmp)
        else:
            tmp = []
            for s, d, v in row:
                if s.startswith("loss"):
                    tmp.append(("W" + s[-1], d, Q(v, 1000)))
                elif s.startswith("base"):
                    tmp.append(("W" + s[-1], d, Q(v * ds[int(s[-1])], 10000)))
                else:
                    tmp.append((s, d, v))
            yield tuple(tmp)


def charges(cat, settings):
    mu, price, indirect, ds = settings
    if cat == "Ux":
        return 2 * price
    if cat.startswith("Uq"):
        return sum(price - (3 - int(k)) * indirect for k in cat[2:] if k != "0")
    if cat.startswith("Uo"):
        return (5 - int(cat[2])) * price
    return 0


def seam_checks(totals):
    """Root in a high K5 with one low exit w. Count all possible ties to w."""
    bounds = {}
    for size in range(1, 5):
        # The root has four mutually adjacent high neighbors and w.
        ne = comb(4, 2) + size - 1
        groups = ["Uc" + str(h) for h in range(6 - size)]
        if size <= 2:
            groups += ["Ux"]
        if size == 1:
            groups += ["Ud0", "Ud1"]
        check(all(c in totals and totals[c] < LIMIT for c in groups), "clique bound")
        bounds[ne] = str(max(totals[c] for c in groups))
    check(set(bounds) == {6, 7, 8, 9}, "low exit coverage")
    return bounds


def check_certificate(raw, cert):
    check(type(cert) is dict and set(cert) == {"scale", "names", "weights"}, "certificate keys")
    den, names, weights = (cert[k] for k in ("scale", "names", "weights"))
    check(type(den) is int and den > 0, "denominator")
    check(type(weights) is list and 0 < len(weights) <= 128, "interval count")
    intervals = len(weights)
    check(len(raw) == 6200, "raw enumeration")
    totals = defaultdict(Q)
    six_fee = Q(0)
    minimum = None
    count = 0
    for i, w in enumerate(weights):
        setting = bin_data(i, intervals)
        rows = list(full_rows(raw, setting))
        check(len(rows) == 6380, "local types")
        needed = sorted({s for row in rows for s, d, x in row if s != "target"})
        check(needed == names, "column mismatch")
        check(type(w) is list and len(w) == 2, "endpoints")
        for side in w:
            check(
                type(side) is list and len(side) == len(names) and all(type(x) is int for x in side),
                "integer vector",
            )
            check(all(x >= 0 for s, x in zip(names, side) if s[0] in "PW"), "multiplier sign")
        left, right = (dict(zip(names + ["target"], side + [den])) for side in w)
        height = max(left["W" + str(h)] + right["W" + str(h)] for h in range(5))
        # A low--six edge can pay directly and for at most 3-k other lows.
        _, price, indirect, _ = setting
        edge_price = price + 3 * (SIX_INDIRECT - indirect)
        w_fee = Q(edge_price * height, 1000) / (1 + Q(5 * i, 7 * intervals))
        # At most three direct and nine indirect appearances in Q stars.
        q_height = max(left[s] + right[s] for s in names if s.startswith("PUq") and len(s) == 5)
        direct, via = boost_loss(setting[0])
        q_fee = q_height * (3 * direct + 9 * via) * Q(9, 8) * Q(9, 5) ** 3 / 10
        six_fee += (w_fee + q_fee) / (2 * den * intervals)
        for cat in labels(rows):
            fee = Q(charges(cat, setting) * height, 1000) / (1 + Q(5 * i, 7 * intervals))
            totals[cat] += (left[cat] + right[cat] + fee) / Q(2 * den * intervals)
        # 10*K^5 times the m-th Bernstein coefficient of mu^d in degree 5.
        B = [
            [
                sum(
                    (10 // comb(5, t)) * comb(m, t) * comb(d, t) * i ** (d - t) * intervals ** (5 - d)
                    for t in range(min(d, m) + 1)
                )
                for d in range(6)
            ]
            for m in range(6)
        ]
        for index, row in enumerate(rows):
            common = lcm(*(x.denominator for s, d, x in row if type(x) is Q))
            L = [0] * 6
            R = [0] * 6
            for name, d, x in row:
                coef = x * common if type(x) is int else x.numerator * (common // x.denominator)
                L[d] += left[name] * coef
                R[d] += right[name] * coef
            # Multiplication by the endpoint shape functions (1-t) and t.
            bern = [0] * 7
            for m, vec in enumerate(B):
                a, b, c, d, e, f = vec
                bern[m] += (6 - m) * (a * L[0] + b * L[1] + c * L[2] + d * L[3] + e * L[4] + f * L[5])
                bern[m + 1] += (m + 1) * (
                    a * R[0] + b * R[1] + c * R[2] + d * R[3] + e * R[4] + f * R[5]
                )
            lo = min(bern)
            check(lo >= 0, f"Bernstein interval {i}, row {index}, minimum {lo}")
            minimum = lo if minimum is None else min(minimum, lo)
            count += 7
    bound = max(totals.values())
    check(len(totals) == 42 and count == 6380 * 7 * intervals, "incomplete certificate")
    check(bound < LIMIT < Q(17328, 100000) < LOG_LOWER, "log integral " + str(bound))
    check(six_fee <= Q(10183, 10**6) < SIX_TOLL, "six fee")
    return dict(
        intervals=intervals,
        raw=len(raw),
        rows=len(rows),
        groups=len(totals),
        checks=count,
        minimum_scaled=minimum,
        maximum=str(bound),
        max_group=max(totals, key=totals.get),
        lower_series=str(LOG_LOWER),
        low_exits=seam_checks(totals),
        six_fee_ceil_millionths=-(-six_fee.numerator * 10**6 // six_fee.denominator),
    )


# Interval ceilings from core456_mixed_k5. Rebuild the polynomials independently.
V6_U = (
    18750,
    16407,
    15124,
    14495,
    14283,
    14417,
    14772,
    15741,
    16646,
    17470,
    18204,
    18842,
    19384,
    19830,
    20185,
    20455,
)


def sixth_rows():
    """Enumerate all colorings, without quotienting by color symmetries."""
    universal = set()
    separated = [set() for _ in range(7)]
    for k, orbits in enumerate((0, 1, 2, 4, 11, 34, 156)):
        if not k:
            continue
        neighborhoods = list(graphs(k))
        check(len(neighborhoods) == orbits, "six graph orbits")
        for a in neighborhoods:
            patterns = []
            for mask in range(1 << k):
                degs = [(a[j] & mask).bit_count() if mask >> j & 1 else 0 for j in range(k)]
                if max(degs) > 2:
                    continue
                one = sum(1 << j for j, d in enumerate(degs) if d)
                two = sum(1 << j for j, d in enumerate(degs) if d == 2)
                patterns.append((mask, mask.bit_count(), sum(degs) // 2, one, two))
            # 0: free six, 1: six with one occupied external neighbor, 2: free five.
            for colors in product(range(3), repeat=k):
                external = sum(1 << j for j, c in enumerate(colors) if c == 1)
                five = sum(1 << j for j, c in enumerate(colors) if c == 2)
                limited = external | five
                z = [0] * 7
                num = [0] * 7
                pairs = 0
                for mask, size, edges, one, two in patterns:
                    if two & limited:
                        continue
                    hits = (mask & external).bit_count()
                    if hits >= 2:
                        # Only nonadjacent pairs can contribute with the root in.
                        pairs += int(size == 2 and not edges)
                        continue
                    d = edges + hits
                    z[d] += 1
                    if size <= 2 and not two and not (one & limited):
                        z[d + size] += 1
                        if size:
                            num[d + size - 1] += size
                row = tuple(z), tuple(num)
                universal.add(row)
                if not five:
                    separated[k].add(row)
                if pairs:
                    z[2] += pairs
                    z[4] += pairs
                    num[3] += 2 * pairs
                    row = tuple(z), tuple(num)
                    universal.add(row)
                    if not five:
                        separated[k].add(row)
    check(len(universal) == 19169, "universal row coverage")
    return sorted(universal), separated


def sixth_bounds(rows, separated, ceilings=V6_U):
    """Bernstein test of 4 U Z - N. Also optimize ceilings by active count."""
    check(len(ceilings) == 16 and all(type(x) is int for x in ceilings), "six vector")
    check(len(rows) == 19169, "six enumeration")
    check([len(group) for group in separated] == [0, 2, 6, 20, 78, 368, 2390], "six subclasses")
    # A row can occur at several sizes. Use the least required number of neighbors.
    sizes = {r: k for k in range(6, 0, -1) for r in separated[k]}
    classified = [(z, n, sizes.get((z, n), 7)) for z, n in rows]
    check(sizes.keys() <= set(rows), "six inclusion")
    totals = [0] * 7
    minimum = None
    for i, u in enumerate(ceilings):
        needed = [0] * 8
        for m in range(7):
            B = [
                sum(
                    (60 // comb(6, t)) * comb(m, t) * comb(d, t) * i ** (d - t) * 16 ** (6 - d)
                    for t in range(min(m, d) + 1)
                )
                for d in range(7)
            ]
            a, b, c, d, e, f, g = B
            for z, n, k in classified:
                lhs = 4 * (a * z[0] + b * z[1] + c * z[2] + d * z[3] + e * z[4] + f * z[5] + g * z[6])
                rhs = 100000 * (
                    a * n[0] + b * n[1] + c * n[2] + d * n[3] + e * n[4] + f * n[5] + g * n[6]
                )
                slack = u * lhs - rhs
                check(lhs > 0 and slack >= 0, "six Bernstein")
                if minimum is None or slack < minimum:
                    minimum = slack
                if rhs > lhs * needed[k]:
                    needed[k] = -(-rhs // lhs)
        for k in range(7):
            totals[k] += max(needed[: k + 1])
    universal = Q(sum(ceilings), 1600000)
    check(universal == Q(55001, 320000) < LOG_LOWER, "six universal integral")
    separated_bounds = [Q(t, 1600000) for t in totals]
    charged = max(2 * q + (6 - k) * SIX_TOLL for k, q in enumerate(separated_bounds))
    check(charged < 2 * LIMIT, "six charged integral")
    return dict(
        rows=len(rows),
        checks=len(rows) * 16 * 7,
        minimum_scaled=minimum,
        universal=str(universal),
        separated=list(map(str, separated_bounds)),
        charged_per_unit=str(charged / 2),
    )


def port_oracle():
    """Independent realization on a clique, its guest and occupied external witnesses."""
    count = 0
    for h in range(1, 6):
        for t in range(min(h, 3)):
            for l in range(6 - h):
                for f in range(h - t):
                    for b in range(h - t - f):
                        for e in range(3):
                            for j in range(1 + (b if e == 1 else 0)):
                                # x is vertex 5. Occupied outside vertices start at 6.
                                edges = list(combinations(range(5), 2)) + [
                                    (5, i) for i in range(4 - t, 5)
                                ]
                                rest = 6
                                for i in range(l + f, 4 - t):
                                    if i < l + f + b - j:
                                        edges.append((i, rest))
                                        rest += 1
                                    elif i >= l + f + b:
                                        edges.extend(((i, rest), (i, rest + 1)))
                                        rest += 2
                                edges.extend((i, rest) for i in range(l + f + b - j, l + f + b))
                                edges.extend((5, rest + i) for i in range(e))
                                a = adjacency(rest + e, edges)
                                results = []
                                for mask in range(64):
                                    sample = mask | (((1 << len(a)) - 1) ^ 63)
                                    deg = [(v & sample).bit_count() for v in a]
                                    used = [i for i in range(len(a)) if sample >> i & 1]
                                    if any(deg[i] > 1 for i in used):
                                        continue

                                    def state(i):
                                        if sample >> i & 1:
                                            return deg[i]
                                        if deg[i] == 0:
                                            return 2
                                        if deg[i] == 1 and not deg[(sample & a[i]).bit_length() - 1]:
                                            return 3
                                        return 4

                                    results.append((sum(deg[i] for i in used) // 2, state(4), state(5)))
                                check(
                                    sorted(results) == sorted(port_values(t, l, f, b, e, j)),
                                    "port states",
                                )
                                count += 1
    check(count == 443, "port coverage")
    return count


def count_graph(a):
    """Exact counts by branching with monotone pruning, allowing degree six."""
    n = len(a)
    caps = [b.bit_count() - 4 for b in a]
    check(all(0 <= x <= 2 for x in caps), "degree range")
    reached = 1
    while True:
        old = reached
        for i in range(n):
            if reached >> i & 1:
                reached |= a[i]
        if old == reached:
            break
    check(reached == (1 << n) - 1, "disconnected test")

    def visit(i, used, full, independent):
        if i == n:
            return 1, int(independent)
        D, I = visit(i + 1, used, full, independent)
        nb = a[i] & used
        if nb & full or nb.bit_count() > caps[i]:
            return D, I
        include = used | 1 << i
        newfull = full | ((1 << i) if nb.bit_count() == caps[i] else 0)
        todo = nb
        while todo:
            bit = todo & -todo
            u = bit.bit_length() - 1
            if (a[u] & include).bit_count() == caps[u]:
                newfull |= bit
            todo ^= bit
        d, j = visit(i + 1, include, newfull, independent and not nb)
        return D + d, I + j

    return visit(0, 0, 0, True)


def brute(a):
    D = I = 0
    for mask in range(1 << len(a)):
        used = [b for i, b in enumerate(a) if mask >> i & 1]
        D += all((b & ~mask).bit_count() >= 4 for b in used)
        I += all(not b & mask for b in used)
    return D, I


def witness():
    """The vertex-count exponent fails, even though the surplus exponent holds."""
    edges = [
        (i + 7 * b, j + 7 * b)
        for b in range(2)
        for i, j in combinations(range(7), 2)
        if (i, j) != (0, 1) and (b or (i, j) != (0, 2))
    ] + [(1, 7)]
    a = adjacency(14, edges)
    check({b.bit_count() for b in a} == {4, 5, 6}, "witness degrees")
    D, I = brute(a)
    check((D, I) == count_graph(a) == (1732, 86) and D**4 > 2**14 * I**4, "mixed counterexample")
    surplus = sum(b.bit_count() - 4 for b in a)
    check(surplus == 24 and D**4 < 2**surplus * I**4, "normalization")
    return dict(n=len(a), surplus=surplus, D=D, I=I)


def interface():
    """Two K6's with their special vertices attached to the ends of K5-e."""
    edges = [(6 * b + i, 6 * b + j) for b in range(2) for i, j in combinations(range(6), 2)]
    edges += [(12 + i, 12 + j) for i, j in combinations(range(5), 2) if (i, j) != (0, 1)]
    a = adjacency(17, edges + [(5, 12), (11, 13)])
    D, I = count_graph(a)
    check((D, I) == brute(a) == (2896, 316) and D**4 < 2**14 * I**4, "interface graph")
    # For each possible state of the low endpoint enumerate (Z, matched v / mu).
    for size in (5, 6):
        choices = [mask for mask in range(1 << size) if mask.bit_count() <= 2]
        z0 = sum(m.bit_count() < 2 for m in choices)
        z1 = len(choices) - z0
        matched = sum(m.bit_count() == 2 and m & 1 for m in choices)
        # matched/(2Z) >= 1/(3+6mu) coefficient by coefficient.
        check(3 * matched >= 2 * z0 and 6 * matched >= 2 * z1, "five budget obstruction")
    check(3**2 > 2**3, "strict log obstruction")
    return dict(n=len(a), D=D, I=I)


def seam_examples():
    """Two K5s, s exits per block to a common low vertex, other exits matched."""
    counts = {}
    for s in range(1, 5):
        edges = [(5 * b + i, 5 * b + j) for b in range(2) for i, j in combinations(range(5), 2)]
        edges += [(i, 5 + i) for i in range(s, 5)]
        edges += [(5 * b + i, 10 + b) for b in range(2) for i in range(s)]
        if s == 1:
            n = 18
            edges += list(product(range(12, 15), range(15, 18)))
        elif s == 2:
            n = 16
            edges += list(combinations(range(12, 16), 2))
        elif s == 3:
            n = 17
            edges += list(combinations(range(12, 17), 2))[1:]
        else:
            n = 12
        edges += [(10 + b, 12 + b * (4 - s) + i) for b in range(2) for i in range(4 - s)]
        a = adjacency(n, edges)
        check([m.bit_count() for m in a] == [5] * 10 + [4] * (n - 10), "seam degrees")
        ne = sum((a[0] & a[i]).bit_count() for i in range(n) if a[0] >> i & 1) // 2
        D, I = count_graph(a)
        check(ne == 5 + s and (D, I) == brute(a) and D**4 < 2**10 * I**4, "seam witness")
        counts[ne] = [D, I]
    return counts


def pad_score(a, blocks, mixed, D, I):
    # Every added cross-edge promotes two vertices from degree 5 to 6.
    offset = 5 * blocks
    degrees = [b.bit_count() for b in a]
    check(
        sorted(degrees[:offset]) == [5] * (offset - 2 * mixed) + [6] * (2 * mixed)
        and all(d == 4 for d in degrees[offset:]),
        "pad degrees",
    )
    surplus = sum(d - 4 for d in degrees)
    check(surplus == offset + 2 * mixed, "pad surplus")
    check(D**4 < 2**surplus * I**4, "pad inequality")
    return Q(D**4, 2**surplus * I**4)


def graph_checks():
    from itertools import combinations as choose

    pads = {
        "K4-e": (4, list(choose(range(4), 2))[1:]),
        "K33-e": (6, list(product(range(3), range(3, 6)))[1:]),
        "K44-e": (8, list(product(range(4), range(4, 8)))[1:]),
        "K34": (7, list(product(range(3), range(3, 7)))),
        "C5": (5, [(i, (i + 1) % 5) for i in range(5)]),
    }
    results = {}
    seeds = []
    for name, (size, pad) in pads.items():
        ends = [x for x, b in enumerate(adjacency(size, pad)) for _ in range(4 - b.bit_count())]
        for blocks in (2, 4):
            # A chain of two cliques, or a cycle of four, with extra parallel
            # connections between different vertices when few pad stubs remain.
            if blocks == 4 and len(ends) < 6:
                continue
            offset = 5 * blocks
            n = offset + size
            E = [(u + 5 * j, v + 5 * j) for j in range(blocks) for u, v in choose(range(5), 2)]
            E += [(offset + u, offset + v) for u, v in pad]
            pairs = (offset - len(ends)) // 2
            slots = [list(range(5 * i, 5 * i + 5)) for i in range(blocks)]
            for p in range(pairs):
                E.append((slots[p % blocks].pop(), slots[(p + 1) % blocks].pop()))
            spare = [s[i] for i in range(5) for s in slots if i < len(s)]
            check(len(ends) == len(spare), "unfilled pad")
            for j in range(len(ends)):
                edges = E + [(y, offset + ends[(i + j) % len(ends)]) for i, y in enumerate(spare)]
                if j == 0 and blocks == 2:
                    seeds.append((n, edges))
                for mixed in (0, 1):
                    extra = []
                    if mixed:
                        extra = [
                            next(
                                (u, v)
                                for u in range(5)
                                for v in range(5, 10)
                                if (u, v) not in edges and (v, u) not in edges
                            )
                        ]
                    a = adjacency(n, edges + extra)
                    D, I = count_graph(a)
                    score = pad_score(a, blocks, mixed, D, I)
                    if j == 0 and n <= 16:
                        check((D, I) == brute(a), "pad count")
                    key = name, blocks, mixed, j
                    results[key] = score
    # Fixed-seed degree-preserving simulated annealing on mixed graphs.
    # A worsening move has probability (new ratio/old ratio)^inverse_temperature.
    seed = 4560123

    def pick(n):
        nonlocal seed
        seed = (1664525 * seed + 1013904223) % (1 << 32)
        return (seed * n) >> 32

    tested = 0
    top = Q(0)
    for n, E in seeds:
        for mixed in (0, 1):
            edges = E.copy()
            if mixed:
                edges.append(
                    next(
                        (u, v)
                        for u in range(5)
                        for v in range(5, 10)
                        if (u, v) not in E and (v, u) not in E
                    )
                )
            D, I = count_graph(adjacency(n, edges))
            for step in range(64):
                i, j = pick(len(edges)), pick(len(edges))
                u, v = edges[i]
                x, y = edges[j]
                if pick(2):
                    x, y = y, x
                if len({u, v, x, y}) < 4 or any(e in edges for e in ((u, x), (x, u), (v, y), (y, v))):
                    continue
                nxt = edges.copy()
                nxt[i], nxt[j] = (u, x), (v, y)
                a = adjacency(n, nxt)
                d, b = count_graph(a)
                score = pad_score(a, 2, mixed, d, b)
                top = max(top, score)
                tested += 1
                r = Q(d * I, b * D)
                if r >= 1 or Q(pick(1 << 32), 1 << 32) < r ** (1 + step // 4):
                    D, I, edges = d, b, nxt
    check(len(results) == 108 and tested == 289, "stress coverage")
    return dict(
        pads=len(results), pad_max=str(max(results.values())), switches=tested, switch_max=str(top)
    )


def rejected(f, message):
    try:
        f()
    except RuntimeError as exc:
        check(str(exc).startswith(message), "unrelated rejection " + str(exc))
        return
    raise RuntimeError("fault survived " + message)


def tests(raw, cert, six, subclasses):
    from copy import deepcopy

    failures = []

    def reject(f, reason):
        rejected(f, reason)
        failures.append(reason)

    edits = [("Uc" + str(h), -10 * cert["scale"], "Bernstein") for h in range(6)]
    for name, val, reason in edits + [
        ("E000", -100 * cert["scale"], "Bernstein"),
        ("W0", -1, "multiplier sign"),
        ("Pa100", -1, "multiplier sign"),
        ("Ud0", True, "integer vector"),
    ]:
        bad = deepcopy(cert)
        bad["weights"][0][0][bad["names"].index(name)] = val
        reject(lambda: check_certificate(raw, bad), reason)
    bad = deepcopy(cert)
    bad["names"][0] = "unknown"
    reject(lambda: check_certificate(raw, bad), "column mismatch")
    reject(lambda: check_certificate(raw[:-1], cert), "raw enumeration")
    reject(lambda: check_certificate(raw, dict(cert, scale=0)), "denominator")
    # An actual K6 inserted into the ordinary high-degree class.
    illegal = local(adjacency(6, combinations(range(6), 2)), [0] * 6, [0] * 6, 0, [5], [], "Uo5_8")
    row = tuple((s, d, v) for (s, d), v in illegal.items())
    reject(lambda: check_certificate([row] + raw[1:], cert), "Bernstein")
    # Making U larger preserves local feasibility but must fail the integral.
    bad = deepcopy(cert)
    bad["weights"][-1][1][bad["names"].index("Uc0")] += cert["scale"]
    reject(lambda: check_certificate(raw, bad), "log integral")
    reject(lambda: parse(b'{"a":1,"a":2}'), "duplicate JSON key")
    reject(lambda: parse(b"1e0"), "non-integer JSON")
    reject(lambda: parse(b"NaN"), "non-integer JSON")
    reject(lambda: sixth_bounds(six[:-1], subclasses), "six enumeration")
    reject(lambda: sixth_bounds(six, subclasses[:-1]), "six subclasses")
    reject(lambda: sixth_bounds(six, subclasses, (V6_U[0] - 1,) + V6_U[1:]), "six Bernstein")
    # At surplus 12 the synthetic ratio 8 is equality. An exponent of 14
    # would accept it. Also reject a mismatched degree profile.
    edges = [(5 * b + i, 5 * b + j) for b in range(2) for i, j in combinations(range(5), 2)]
    a = adjacency(10, edges + [(i, i + 5) for i in range(5)] + [(0, 6)])
    reject(lambda: pad_score(a, 2, 1, 8, 1), "pad inequality")
    reject(lambda: pad_score(a, 2, 0, 1, 1), "pad degrees")
    check(len(failures) == 23, "fault coverage")
    return len(failures)


# ---------------------------------------------------------------------------
# The 5--6 seam. Notation and proofs are in PROOF_V5V6_CLOSURE.md.
# ---------------------------------------------------------------------------

FUNCTIONALS = ("K", "B", "A", "C0", "C1")
BINS = 16
COMBOS = tuple((r, s) for r in range(1, 7) for s in range(7 - r))


def capped_groups(indices, ext, rooted):
    """Partitions of type-1 vertices by witness, with witness capacity 1 or 2.

    Capacity 2 is redundant for a pair, unless the witness is the six seen by a root.
    """
    ones = [i for i in indices if ext[i] == 1]
    for partition in parts(ones):
        big = [
            k for k, x in enumerate(partition) if x.bit_count() >= 3 or any(x >> r & 1 for r in rooted)
        ]
        for choice in product((1, 2), repeat=len(big)):
            caps = [1] * len(partition)
            for k, c in zip(big, choice):
                caps[k] = c
            group = [0] * len(ext)
            cap = [1] * len(ext)
            for x, c in zip(partition, caps):
                for i in indices:
                    if x >> i & 1:
                        group[i] = x
                        cap[i] = c
            yield group, cap


def capped_samples(a, ext, group, cap):
    n = len(a)
    for mask in range(1 << n):
        used = [i for i in range(n) if mask >> i & 1]
        if any((mask & group[i]).bit_count() > cap[i] for i in used):
            continue
        degree = [(b & mask).bit_count() + x for b, x in zip(a, ext)]
        if any(degree[i] > 1 for i in used):
            continue
        power = sum(degree[i] + ext[i] for i in used) // 2
        states = []
        for i, b in enumerate(a):
            if mask >> i & 1:
                state = degree[i]
            elif degree[i] == 0:
                state = 2
            elif degree[i] > 1:
                state = 4
            elif b & mask:
                state = 3 + degree[(b & mask).bit_length() - 1]
            elif group[i]:
                state = 3 + int((group[i] & mask).bit_count() >= cap[i])
            else:
                state = 4
            states.append(state)
        yield power, states, mask


def transfer(row, d, states, mask, v, sixes, single, occupied, group, cap):
    """Receipts at five v from its six-neighbors, for one local sample."""
    put(row, "K", d, 2 * sixes)
    if occupied:
        put(row, "B", d, -2 * occupied)
    elif states[v] == 2:
        put(row, "A", d, 2 * sixes)
    if single and not mask >> v & 1 and states[v] == 3:
        # The unique occupied outside neighbor is a six of current degree dx < 2.
        dx = 2 - cap[v] + (group[v] & mask).bit_count()
        check(dx in (0, 1), "residual six capacity")
        put(row, "C%d" % dx, d, 2)


def freeze(row):
    return tuple(sorted((n, d, v) for (n, d), v in row.items() if v))


def has_k4(h):
    return any(
        all(h[i] >> j & 1 for i, j in combinations(c, 2)) for c in combinations(range(len(h)), 4)
    )


def spoke_labels(h):
    out = []
    for b in h:
        links = sum((v & b).bit_count() for i, v in enumerate(h) if b >> i & 1) // 2
        out.append("%d%d" % (b.bit_count(), links))
    return out


def marked_rows(row, cat, h, ext, group, cap):
    n = len(h)
    for tri in combinations(range(n if n > 3 else 0), 3):
        bits = sum(1 << i for i in tri)
        if not all(h[i] == bits ^ (1 << i) for i in tri):
            continue
        if len({ext[i] for i in tri}) > 1 or (
            ext[tri[0]] == 1 and any(group[i] & bits != bits or cap[i] != 1 for i in tri)
        ):
            continue
        marked = row.copy()
        for (name, d), v in row.items():
            if name.startswith("E21"):
                put(marked, "EM" + name[-1], d, v)
            if name == cat:
                put(marked, "M", d, 3 * v)
        yield marked


def shared_six_rows():
    """Fives without six-neighbors: three or more high neighbors share a six of residual two."""
    for n in range(3, 6):
        for h in graphs(n):
            if has_k4(h):
                continue
            a = tuple(b | 1 << n for b in h) + ((1 << n) - 1,)
            cat = "Uo%d_%d" % (n, sum(x.bit_count() for x in h) // 2)
            names = spoke_labels(h)
            for ye in product(*[(0,) if a[i].bit_count() == 5 else (0, 1, 2) for i in range(n)]):
                for blocked in range(1 + int(n < 5)):
                    ext = list(ye) + [2 * blocked]
                    for group, cap in capped_groups(range(n), ext, ()):
                        if max(cap) == 1:
                            continue
                        row = defaultdict(int)
                        for d, st, mask in capped_samples(a, ext, group, cap):
                            put(row, cat, d, 2)
                            if st[n] == 1:
                                put(row, "target", d - 1, -1)
                            for i, label in enumerate(names):
                                if label[0] != "4":
                                    edge(row, label, d, st[n], st[i])
                        q = ye.count(0)
                        if n < 5:
                            for j in range(n + 1):
                                w = 2 ** min(j, q)
                                put(row, "P" + cat + str(j), 0, (-8 if blocked else 5 - n) * w)
                        if cat == "Uo3_3":
                            put(row, "q%d%d" % (q, blocked), 0, 1)
                        yield row
                        yield from marked_rows(row, cat, h, ext, group, cap)


def seam_ordinary():
    for n in range(5):
        for index, h in enumerate(graphs(n)):
            if has_k4(h):
                continue
            a = tuple(b | 1 << n for b in h) + ((1 << n) - 1,)
            names = spoke_labels(h)
            for s in range(1, 6 - n):
                low = 5 - n - s
                cat = "Vo%d_%d_%d" % (n, index, s)
                outside = [("free", 0, 0), ("six", 1, 1)] + [("full", 2, o) for o in range(1, s + 1)]
                if low:
                    outside += [("low", 2, o) for o in range(s + 1)]
                for ye in product(*[(0,) if a[i].bit_count() == 5 else (0, 1, 2) for i in range(n)]):
                    q = ye.count(0)
                    for kind, re, o in outside:
                        ext = list(ye) + [re]
                        for group, cap in capped_groups(range(n + 1), ext, [n] if re == 1 else []):
                            row = defaultdict(int)
                            for d, st, mask in capped_samples(a, ext, group, cap):
                                put(row, cat, d, 2)
                                transfer(row, d, st, mask, n, s, kind == "six", o, group, cap)
                                if st[n] == 1:
                                    put(row, "target", d - 1, -1)
                                for i, label in enumerate(names):
                                    if label[0] != "4":
                                        edge(row, label, d, st[n], st[i])
                            if low:
                                for j in range(n + 1):
                                    w = (-8 if kind == "low" else low) * 2 ** min(j, q)
                                    put(row, "P%s_%d0" % (cat, j), 0, w)
                                    if not o:
                                        put(row, "P%s_%d1" % (cat, j), 0, w)
                            yield cat, row
                            for marked in marked_rows(row, cat, h, ext, group, cap):
                                yield cat, marked


def seam_diamonds():
    core = list(combinations(range(6), 2))[1:]
    for count in range(2):
        cuts = [(i, 6 + i) for i in range(count)]
        a = adjacency(6 + count, core + cuts)
        tips = list(range(count, 2))
        for s in range(1, 3 - count):
            cat = "Vd%d_%d" % (count, s)
            for hx in product((0, 1, 2), repeat=count):
                for six in combinations(tips, s):
                    for te in product((0, 1, 2), repeat=len(tips)):
                        if any(e == 1 and t not in six for t, e in zip(tips, te)):
                            continue
                        ext = [0] * (6 + count)
                        ext[6:] = hx
                        for t, e in zip(tips, te):
                            ext[t] = e
                        for group, cap in capped_groups(range(6 + count), ext, six):
                            row = defaultdict(int)
                            for d, st, mask in capped_samples(a, ext, group, cap):
                                put(row, cat, d, 12)
                                for t in six:
                                    transfer(row, d, st, mask, t, 1, ext[t] == 1, int(ext[t] > 0), group, cap)
                                matched = sum(st[i] == 1 for i in range(6))
                                if matched:
                                    put(row, "target", d - 1, -matched)
                                for u, v in cuts:
                                    edge(row, "00", d, st[u], st[v])
                            yield cat, row


def seam_fans():
    a = adjacency(6, list(combinations(range(5), 2)) + [(i, 5) for i in range(3)])
    # One outside slot at 3 and at 4, two at the guest 5. L low, S six; 0 vacant, 1 open, 2 full.
    for slots in product(("L0", "L2", "S0", "S1", "S2"), repeat=4):
        s = sum(k[0] == "S" for k in slots)
        if not s or slots[2] > slots[3]:
            continue
        cat = "Vx_%d" % s
        ext = [0] * 6
        sixes = [0] * 6
        occupied = [0] * 6
        for v, k in zip((3, 4, 5, 5), slots):
            ext[v] = min(2, ext[v] + int(k[1]))
            sixes[v] += k[0] == "S"
            occupied[v] += k[0] == "S" and k[1] != "0"
        for group, cap in capped_groups(range(6), ext, [v for v in (3, 4, 5) if ext[v] == 1]):
            row = defaultdict(int)
            for d, st, mask in capped_samples(a, ext, group, cap):
                put(row, cat, d, 12)
                for v in (3, 4, 5):
                    if sixes[v]:
                        transfer(row, d, st, mask, v, sixes[v], ext[v] == 1, occupied[v], group, cap)
                matched = sum(st[i] == 1 for i in range(6))
                if matched:
                    put(row, "target", d - 1, -matched)
            yield cat, row


def seam_share(h, s, l, f, b, g, b6, state):
    return "S%d%d_%d%d%d%d%d%s" % (h, s, l, f, b, g, b6, state)


def seam_cliques():
    for h in range(5):
        for s in range(1, 6 - h):
            k = 5 - h - s
            cat = "Vc%d_%d" % (h, s)
            for l, f, b, g, u1, u2 in product(
                range(k + 1), range(h + 1), range(h + 1), range(s + 1), range(s + 1), range(s + 1)
            ):
                if f + b > h or g + u1 + u2 > s:
                    continue
                a = l + f + g
                c = comb(a, 2)
                b6 = u1 + u2
                row = defaultdict(int)
                for d, z in ((0, 1 + a), (1, c + b + b6)):
                    put(row, cat, d, 10 * z)
                    put(row, "K", d, 2 * s * z)
                    put(row, "B", d, -2 * (s - g) * z)
                put(row, "target", 0, -2 * c - b - b6)
                put(row, "A", 0, 2 * g)
                put(row, "C0", 0, 2 * u2)
                put(row, "C1", 0, 2 * u1)
                for state, mult in zip("fbu", (f, b, h - f - b)):
                    if mult:
                        put(row, seam_share(h, s, l, f, b, g, b6, state), 0, -mult)
                if k:
                    loss = 654 * l + 1000 * l * (a - 1) - 852 * (k * a - l)
                    put(row, "loss%d%d_%d" % (h, h, s), 0, 2 * loss)
                    put(row, "base%d%d_%d" % (h, h, s), 0, -2 * k)
                    for j, j6 in product(range(h + 1), range(s + 1)):
                        w = (9 * l - 8 * k) * comb(f, j) * comb(g, j6)
                        put(row, "Pl%d%d_%d%d" % (h, s, j, j6), 0, w)
                yield cat, row


def seam_ports():
    for h in range(1, 5):
        for s in range(1, 6 - h):
            for t in range(min(h, 3)):
                for l, f, b, g, b6 in product(
                    range(6 - h - s), range(h - t), range(h - t), range(s + 1), range(s + 1)
                ):
                    if f + b > h - t - 1 or g + b6 > s:
                        continue
                    guests = [(0, 0, 0), (2, 0, 0)] + [(1, j, 0) for j in range(b + 1)]
                    guests += [(1, 0, j) for j in range(1, b6 + 1)]
                    for e, j, j6 in guests:
                        row = defaultdict(int)
                        for d, sv, sx in port_values(t, l + g, f, b + b6, e, j + j6):
                            edge(row, ("00", "10", "21")[t], d, sv, sx)
                            if h == 3 and t == 2:
                                edge(row, "M", d, sv, sx)
                                put(row, "M", d, -2)
                        put(row, seam_share(h, s, l, f + t + 1, b, g, b6, "f"), 0, 1)
                        if e != 2:
                            name = seam_share(h, s, l, f, b - j + (1 - e) * (t + 1), g, b6 - j6, "bu"[e])
                            put(row, name, e, 1)
                        for i, i6, m in product(range(6 - h - s), range(s + 1), range(h - t)):
                            w = comb(l, i) * comb(f, m) * comb(g, i6)
                            if w:
                                name = "Pa%d%d%d_%d%d%d" % (h, s, t, i, i6, m)
                                put(row, name, 0, w)
                                if e != 2:
                                    put(row, name, e, -w * (1 << (4 - t)))
                        yield "port", row


def seam_rows():
    counts = {}
    rows = []
    for generator in (seam_ordinary, seam_diamonds, seam_fans, seam_cliques, seam_ports):
        types = {(cat, freeze(row)) for cat, row in generator()}
        counts[generator.__name__] = len(types)
        rows += sorted(types)
    return rows, counts


def six_task(k, a):
    """Local rows at a six with active neighborhood a. Colors: 0 free six, 1 open six, 2 free five."""
    out = set()
    patterns = []
    for mask in range(1 << k):
        degs = [(a[j] & mask).bit_count() if mask >> j & 1 else 0 for j in range(k)]
        if max(degs, default=0) > 2:
            continue
        one = sum(1 << j for j, d in enumerate(degs) if d)
        two = sum(1 << j for j, d in enumerate(degs) if d == 2)
        clear = sum(1 << j for j in range(k) if not mask >> j & 1 and not a[j] & mask)
        patterns.append((mask, mask.bit_count(), sum(degs) // 2, one, two, clear))
    for colors in product(range(3), repeat=k):
        external = sum(1 << j for j, c in enumerate(colors) if c == 1)
        fives = [j for j, c in enumerate(colors) if c == 2]
        limited = external | sum(1 << j for j in fives)
        z = [0] * 7
        num = [0] * 7
        x = [0] * 7
        rec = {j: [[0] * 7 for _ in range(3)] for j in fives}  # A, C0, C1
        pairs = 0
        for mask, size, edges, one, two, clear in patterns:
            if two & limited:
                continue
            hits = (mask & external).bit_count()
            if hits >= 2:
                pairs += int(size == 2 and not edges)
                continue
            d = edges + hits
            z[d] += 1
            for j in fives:
                if clear >> j & 1:
                    rec[j][0][d] += 1
            if size <= 2 and not one & limited:
                z[d + size] += 1
                x[d + size] += 1
                if size:
                    num[d + size - 1] += size
                if size < 2:
                    for j in fives:
                        if clear >> j & 1:
                            rec[j][1 + size][d + size] += 1
        out.add(
            (
                k,
                pairs,
                tuple(z),
                tuple(num),
                tuple(x),
                tuple(sorted(tuple(map(tuple, rec[j])) for j in fives)),
            )
        )
    return out


def seam_six_rows():
    rows = set()
    for k in range(7):
        for a in graphs(k):
            rows |= six_task(k, a)
    return sorted(rows)


def path_loss(mu, sixes):
    """Loss in one PUq term when the deleted high neighbor of the low has up to `sixes` sixes."""
    best = Q(0)
    for k in range(3):
        for j in range(3 - k):
            old = deletion_factor(mu, j)
            for a in range(1, min(sixes, 3 - j) + 1):
                new = 1 + mu + (1 - mu) * Q(16, 17) ** (3 - j - a) * Q(32, 33) ** a
                best = max(best, boost(mu, k) * (1 - old / new))
    return best


def low_exits(cat):
    """Upper bounds: chargeable low exits per block, low exits at a five that also sees a six, roots."""
    if cat.startswith("Vo"):
        n, _, s = map(int, cat[2:].split("_"))
        return 5 - n - s, s, 1
    if cat.startswith("Vx"):
        s = int(cat[-1])
        return min(2, 4 - s), min(2, s), 6
    return 0, 1, 1


def degree_five_basis(i):
    return [
        [
            sum(
                (10 // comb(5, t)) * comb(m, t) * comb(d, t) * i ** (d - t) * BINS ** (5 - d)
                for t in range(min(d, m) + 1)
            )
            for d in range(6)
        ]
        for m in range(6)
    ]


def five_minimum(rows, left, right, basis, why):
    """Least of the seven Bernstein coefficients (scaled by a positive integer) over the rows."""
    minimum = None
    for row in rows:
        common = lcm(*(x.denominator for _, _, x in row if type(x) is Q))
        L = [0] * 6
        R = [0] * 6
        for name, d, x in row:
            coef = x * common if type(x) is int else x.numerator * (common // x.denominator)
            L[d] += left[name] * coef
            R[d] += right[name] * coef
        bern = [0] * 7
        for m, vec in enumerate(basis):
            bern[m] += (6 - m) * sum(map(mul, vec, L))
            bern[m + 1] += (m + 1) * sum(map(mul, vec, R))
        lo = min(bern)
        check(lo >= 0, why)
        minimum = lo if minimum is None else min(minimum, lo)
    return minimum


def seam_names(rows):
    names = {seam_name(cat, s) for cat, row in rows for s, d, v in row}
    names = {s for s in names if s[0] in "VPSWKBAC"}
    names |= {"%s:%s" % (f, c) for c in seam_categories(rows) for f in FUNCTIONALS}
    names |= {"F%d%d" % c for c in COMBOS} | {"mx", "kb"}
    return sorted(names)


def seam_categories(rows):
    return sorted({cat for cat, row in rows if cat != "port"})


def seam_name(cat, s):
    if s in FUNCTIONALS:
        return s + ":" + cat
    if s[:4] in ("loss", "base"):
        return "W" + s[5:]
    return s


def seam_expand(rows, ds):
    for cat, row in rows:
        out = []
        for s, d, v in row:
            if s.startswith("loss"):
                v = Q(v, 1000)
            elif s.startswith("base"):
                v = Q(v * ds[int(s[4])], 10000)
            out.append((seam_name(cat, s), d, v))
        yield tuple(out)


def endpoints(cert, i):
    """Merged multipliers at both ends of bin i, all over one denominator."""
    base, seam = cert["base"], cert["seam"]
    out = []
    for side in range(2):
        old, new = base["weights"][i][side], seam["weights"][i][side]
        check(type(new) is list and len(new) == len(seam["names"]), "seam vector")
        check(all(type(x) is int for x in new), "seam integer")
        values = dict(zip(base["names"], old))
        for s, x in zip(seam["names"], new):
            check(s[0] not in "PWF" or x >= 0, "seam sign")
            values[s] = x
        values["target"] = base["scale"]
        out.append(values)
    return out


def maximal(vectors):
    vectors = sorted(set(vectors))
    return [
        t for t in vectors if not any(u != t and all(x <= y for x, y in zip(t, u)) for u in vectors)
    ]


FIELD = 16  # bytes


def packed_maximum(table):
    """Return a function giving max over t in table of sum x_k t_k, for 0 <= x_k < 2**60.

    All inner products are computed at once in fixed-width fields of one integer. A field is
    shifted by half its range, so big-endian unsigned order is the order of the integers.
    """
    width = 8 * FIELD
    half = 1 << (width - 1)
    check(max(sum(map(abs, t)) for t in table) << 60 < half, "field width")
    columns = [sum(x << (width * i) for i, x in enumerate(col)) for col in zip(*table)]
    shift = sum(half << (width * i) for i in range(len(table)))
    size = FIELD * len(table)
    starts = range(0, size, FIELD)

    def best(key):
        data = (sum(map(mul, key, columns)) + shift).to_bytes(size, "big")
        return int.from_bytes(max([data[i : i + FIELD] for i in starts]), "big") - half

    return best


def six_minimum(rows, left, right, scale, i, categories):
    """All eight Bernstein coefficients of every six inequality, for every (fives, sixes) count.

    The degree-six Bernstein matrix is multiplied by 60*16^6 and the linear endpoint shapes by 7.
    """
    M = [
        [
            sum(
                (60 // comb(6, t)) * comb(m, t) * comb(d, t) * i ** (d - t) * 16 ** (6 - d)
                for t in range(min(m, d) + 1)
            )
            for d in range(7)
        ]
        for m in range(7)
    ]
    zero = [0] * 7
    minimum = None
    count = 0
    ends = (left, right)
    for v in ends:
        for c in categories:
            k, b, a = (v["%s:%s" % (f, c)] for f in "KBA")
            check(v["mx"] >= k and v["mx"] >= k + a and v["kb"] >= k - b, "envelope")
        check(v["mx"] >= 0, "envelope sign")
        for r, s in COMBOS:
            check(v["F%d%d" % (r, s)] >= r * v["mx"], "six floor")
    for q in range(8):
        lb = [(7 - q) * x for x in M[q]] if q < 7 else zero
        rb = [q * x for x in M[q - 1]] if q else zero
        both = [x + y for x, y in zip(lb, rb)]
        cache_poly = {}

        def ev(p):
            hit = cache_poly.get(p)
            if hit is None:
                hit = cache_poly[p] = (sum(map(mul, lb, p)), sum(map(mul, rb, p)))
                check(0 <= min(hit) and max(hit) < 1 << 60, "coordinate range")
            return hit

        table = [
            tuple(sign * v["%s:%s" % (f, c)] for f, sign in zip(FUNCTIONALS, (1, -1, 1, 1, 1)) for v in ends)
            for c in categories
        ]
        # Every coordinate it meets is nonnegative, so componentwise dominated classes are redundant.
        idle_best = packed_maximum(maximal(t[:4] for t in table))
        full_best = packed_maximum(maximal(table))
        envelope = {}
        F = {c: (left["F%d%d" % c], right["F%d%d" % c]) for c in COMBOS}
        pair_gain = {}
        for (r, s), (fl, fr) in F.items():
            pair_gain[r, s] = (
                2 * (lb[2] * (fl - r * left["mx"]) + rb[2] * (fr - r * right["mx"]))
                + 2 * (lb[4] * (fl - r * left["kb"]) + rb[4] * (fr - r * right["kb"]))
                - 2 * both[3] * scale
            )
        for k, pairs, z, num, x, fives in rows:
            zl, zr = ev(z)
            xl, xr = ev(x)
            key = (zl, zr, xl, xr)
            idle = envelope.get(key)
            if idle is None:
                idle = envelope[key] = idle_best(key)
            total = sum(ev(num)) * scale
            for five in fives:
                full = key + ev(five[0]) + ev(five[1]) + ev(five[2])
                e = envelope.get(full)
                if e is None:
                    e = envelope[full] = full_best(full)
                total += 2 * e
            active = len(fives)
            for (r, s), (fl, fr) in F.items():
                if r < active or s < k - active:
                    continue
                slack = 2 * (fl * zl + fr * zr) - total - 2 * (r - active) * idle
                slack += min(0, pairs * pair_gain[r, s])
                count += 1
                if minimum is None or slack < minimum:
                    check(slack >= 0, "seam six Bernstein")
                    minimum = slack
    return minimum, count


def seam_bin(cert, i, raw5, extra, rows6, parts_to_run=(0, 1, 2)):
    """Every degree-five and degree-six inequality of bin i, plus this bin's integral contributions."""
    left, right = endpoints(cert, i)
    scale = cert["base"]["scale"]
    setting = bin_data(i, BINS)
    basis = degree_five_basis(i)
    out = {}
    categories = seam_categories(raw5)
    old_height = max(left["W%d" % h] + right["W%d" % h] for h in range(5))
    for s in cert["seam"]["names"]:
        if s[0] == "W":
            check(left[s] + right[s] <= old_height, "low-port height")
    if 0 in parts_to_run:
        rows = list(full_rows(extra, setting))
        out["shared"] = five_minimum(rows, left, right, basis, "shared-six Bernstein"), 7 * len(rows)
    if 1 in parts_to_run:
        out["five"] = (
            five_minimum(seam_expand(raw5, setting[3]), left, right, basis, "seam five Bernstein"),
            7 * len(raw5),
        )
    if 2 in parts_to_run:
        out["six"] = six_minimum(rows6, left, right, scale, i, categories)
    return out


def seam_integrals(cert, categories):
    """Integrated bounds after every edge charge. Exact rationals."""
    totals = defaultdict(Q)
    scale = cert["base"]["scale"]
    for i in range(BINS):
        left, right = endpoints(cert, i)
        mu, price, indirect, ds = bin_data(i, BINS)
        height = max(left["W%d" % h] + right["W%d" % h] for h in range(5))
        q_height = max(left[s] + right[s] for s in left if s.startswith("PUq") and len(s) == 5)
        unit = Q(1, 2 * scale * BINS)
        for cat in categories:
            exits, sixes, roots = low_exits(cat)
            fee = Q(exits * price * height, 1000) / (1 + Q(5 * i, 7 * BINS))
            path = 3 * exits * q_height * path_loss(mu, sixes) * Q(9, 8) * Q(9, 5) ** 3 / 10
            totals[cat] += (left[cat] + right[cat] + (fee + path) / roots) * unit
        for r, s in COMBOS:
            name = "F%d%d" % (r, s)
            totals[name] += (left[name] + right[name]) * unit
    fives = {c: totals[c] for c in categories}
    sixes = {(r, s): totals["F%d%d" % (r, s)] + (6 - r - s) * SIX_TOLL for r, s in COMBOS}
    check(max(fives.values()) < LIMIT, "seam five integral")
    check(max(sixes.values()) < 2 * LIMIT, "seam six integral")
    return fives, sixes


EXPECTED_ROWS = {
    "seam_ordinary": 3165,
    "seam_diamonds": 34,
    "seam_fans": 219,
    "seam_cliques": 1161,
    "seam_ports": 1453,
}
EXPECTED_OTHER = (849, 40303)  # shared-six rows, rows at a six


# ---------------------------------------------------------------------------
# Independent oracle: rows rebuilt from the definitions on actual graphs.
# ---------------------------------------------------------------------------


def feasible_sets(a):
    caps = [b.bit_count() - 4 for b in a]
    out = []

    def visit(i, used):
        if i == len(a):
            out.append(used)
            return
        visit(i + 1, used)
        new = used | 1 << i
        if all((a[j] & new).bit_count() <= caps[j] for j in range(i + 1) if new >> j & 1):
            visit(i + 1, new)

    visit(0, 0)
    return out


def induced_code(a, vertices):
    """Index of the induced graph in the list graphs(n)."""
    n = len(vertices)
    pairs = list(combinations(range(n), 2))
    for index, h in enumerate(graphs(n)):
        for p in permutations(vertices):
            if all((a[p[u]] >> p[v] & 1) == (h[u] >> v & 1) for u, v in pairs):
                return index, sum(x.bit_count() for x in h) // 2
    raise RuntimeError("isomorphism")


def bits(x):
    return [i for i in range(x.bit_length()) if x >> i & 1]


def classify(a):
    """Block category of every five that sees a six, by the definition of the partition."""
    deg = [b.bit_count() for b in a]
    five = sum(1 << i for i, d in enumerate(deg) if d == 5)
    six = sum(1 << i for i, d in enumerate(deg) if d == 6)
    cliques = [
        sum(1 << i for i in c)
        for c in combinations(bits(five), 5)
        if all(a[u] >> v & 1 for u, v in combinations(c, 2))
    ]
    blocks = []
    done = 0
    for x, y in combinations(cliques, 2):
        if x & y:
            check((x & y).bit_count() == 4 and not (x | y) & done, "clique overlap")
            blocks.append(("d", x | y))
            done |= x | y
    for c in cliques:
        if c & done:
            continue
        guests = [v for v in bits(five & ~c) if (a[v] & c).bit_count() == 3]
        fan = [v for v in guests if (a[v] & five).bit_count() == 3]
        high = sum((a[v] & five & ~c).bit_count() for v in bits(c))
        if fan and high == 3:
            blocks.append(("x", c | 1 << fan[0]))
            done |= c | 1 << fan[0]
        else:
            blocks.append(("c", c))
            done |= c
    blocks += [("o", 1 << v) for v in bits(five & ~done)]
    out = []
    for kind, block in blocks:
        s = sum((a[v] & six).bit_count() for v in bits(block))
        exits = sum((a[v] & five & ~block).bit_count() for v in bits(block))
        if kind == "o":
            v = bits(block)[0]
            index, ne = induced_code(a, bits(a[v] & five))
            cat = "Vo%d_%d_%d" % (exits, index, s) if s else "Uo%d_%d" % (exits, ne)
            region = block | a[v] & five
        elif kind == "d":
            cat = "Vd%d_%d" % (exits, s) if s else "Ud%d" % exits
            region = block
            for v in bits(block):
                region |= a[v] & five
        elif kind == "x":
            cat = "Vx_%d" % s if s else "Ux"
            region = block
        else:
            cat = "Vc%d_%d" % (exits, s) if s else "Uc%d" % exits
            region = block
        out.append((cat, block, region))
    return deg, five, six, out


def receipt(a, deg, sample, v, x):
    """Transfer functionals active on the edge from five v to six x."""
    seen = a[v] & sample
    names = [("K", 1)]
    if sample >> x & 1:
        names.append(("B", -1))
    if not sample >> v & 1:
        if not seen:
            sixes = sum(1 for y in bits(a[v]) if deg[y] == 6)
            check(sixes > 0, "six neighbor")
            names.append(("A", 1))
        elif seen == 1 << x and (a[x] & sample).bit_count() < 2:
            names.append(("C%d" % (a[x] & sample).bit_count(), 1))
    return names


def clique_size(cat):
    h, _, s = cat[2:].partition("_")
    return int(h), int(s or 0)


def oracle_graphs():
    """Connected graphs with degrees 4, 5, 6 and many 5--6 edges, from a fixed generator."""
    seed = 90210

    def pick(n):
        nonlocal seed
        seed = (1664525 * seed + 1013904223) % (1 << 32)
        return (seed * n) >> 32

    out = []
    # A clique with ports to sixes, a diamond with six tips, a fan with a six, then random graphs.
    k5 = list(combinations(range(5), 2))
    k6e = list(combinations(range(6), 2))[1:]
    fan = k5 + [(i, 5) for i in range(3)]
    out.append((11, k5 + [(i, 5 + i % 3) for i in range(5)], {}))
    out.append((12, k6e + [(0, 6), (1, 6)], {6: 6}))
    out.append((13, k6e + [(0, 6), (1, 7)], {6: 6, 7: 5}))
    out.append((12, fan + [(3, 6), (4, 7), (5, 6), (5, 8)], {6: 6, 7: 6, 8: 4}))
    out.append((12, fan + [(3, 6), (4, 6), (5, 6), (5, 7)], {6: 6, 7: 6}))
    out.append((13, fan + [(3, 6), (4, 7), (5, 7), (5, 8)], {6: 4, 7: 6, 8: 4}))
    # A clique with three ports to one guest that has a fourth high neighbor, plus a six port.
    out.append((13, fan + [(3, 6), (4, 7), (5, 7), (5, 8)], {6: 6, 7: 5, 8: 4}))
    out += [(n, [], {}) for n in (8, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12)]
    result = []
    for n, core, forced in out:
        closed = (6 if n > 11 else 5) if core else 0
        for attempt in range(4000):
            target = [5] * closed + [6 if pick(5) < 2 else 5 if pick(3) else 4 for _ in range(n - closed)]
            target = [forced.get(i, d) for i, d in enumerate(target)]
            edges = set(core)
            degree = [sum(i in e for e in edges) for i in range(n)]
            for _ in range(40 * n):
                u, v = sorted((pick(n), pick(n)))
                if u == v or (u, v) in edges or u < closed:
                    continue
                if degree[u] < target[u] and degree[v] < target[v]:
                    edges.add((u, v))
                    degree[u] += 1
                    degree[v] += 1
            if any(not 4 <= d <= 6 for d in degree) or (core and degree[:closed] != [5] * closed) or any(degree[i] != d for i, d in forced.items()):
                continue
            a = adjacency(n, sorted(edges))
            reach = 1
            for _ in range(n):
                for i in bits(reach):
                    reach |= a[i]
            mixed = sum(degree[u] + degree[v] == 11 for u, v in edges)
            if reach == (1 << n) - 1 and mixed >= 4 and a not in result:
                result.append(a)
                break
        else:
            raise RuntimeError("oracle graph")
    return result


def full_state(a, sample, v):
    seen = a[v] & sample
    k = seen.bit_count()
    if sample >> v & 1:
        return k
    if k == 0:
        return 2
    u = seen.bit_length() - 1
    return 3 if k == 1 and (a[u] & sample).bit_count() < a[u].bit_count() - 4 else 4


def edge_label(a, five, u, v):
    common = a[u] & a[v] & five
    links = sum((a[w] & common).bit_count() for w in bits(common)) // 2
    return "%d%d" % (common.bit_count(), links)


def clique_share(a, deg, block, sample, h, s, guest=None):
    """Share names at an exterior with the clique empty, for one high port or all of them."""
    count = defaultdict(int)
    states = []
    for v in bits(block):
        p = bits(a[v] & ~block)[0]
        k = (a[p] & sample).bit_count()
        state = "f" if not sample >> p & 1 else "b" if k < deg[p] - 4 else "u"
        count[deg[p], state] += 1
        if deg[p] == 5 and guest in (None, p):
            states.append(state)
    l, f, b = count[4, "f"], count[5, "f"], count[5, "b"]
    if s:
        return [seam_share(h, s, l, f, b, count[6, "f"], count[6, "b"], x) for x in states]
    return [share(h, l, f, b, x) for x in states]


def reference_rows(raw, raw5):
    """Generated rows without the insertion, low-port and marked-triangle terms."""
    allowed = defaultdict(set)
    tagged = list(raw5)
    for row in raw:
        cat = next((s for s, _, _ in row if s[0] == "U"), "port")
        tagged.append((cat, row))
    for cat, row in tagged:
        short = tuple(
            t for t in row if t[0][0] not in "PMlbq" and t[0][:2] != "EM"
        )
        allowed[cat].add(short)
    return allowed


def oracle(cert, allowed, index, a):
    """Check generated rows and six inequalities on every exterior of one graph."""
    deg, five, six, blocks = classify(a)
    sets = feasible_sets(a)
    D = len(sets)
    I = sum(all(not a[i] & s for i in bits(s)) for s in sets)
    surplus = sum(d - 4 for d in deg)
    check(D**4 < 2**surplus * I**4, "oracle surplus inequality")
    cats = {v: cat for cat, block, region in blocks for v in bits(block)}
    power = {s: sum((a[i] & s).bit_count() for i in bits(s)) // 2 for s in sets}
    tested = 0
    seen = set()
    for cat, block, region in blocks:
        seen.add(cat)
        cuts = []
        if cat[1] in "od":
            for v in bits(block):
                for u in bits(a[v] & five & ~block):
                    label = edge_label(a, five, u, v) if cat[1] == "o" else "00"
                    if label[0] != "4":
                        cuts.append((v, u, label))
        local_sums = defaultdict(lambda: defaultdict(int))
        for s in sets:
            outside = s & ~region
            d = power[s] - power[outside]
            row = local_sums[outside]
            row[cat, d] += 2 * block.bit_count()
            hit = sum((a[v] & s).bit_count() for v in bits(block & s))
            if hit:
                row["target", d - 1] -= hit
            for v in bits(block):
                for x in bits(a[v] & six):
                    for name, sign in receipt(a, deg, s, v, x):
                        row[name, d] += 2 * sign
            for v, u, label in cuts:
                edge(row, label, d, full_state(a, s, v), full_state(a, s, u))
        ports = defaultdict(int)
        if cat[1] == "c":
            for outside, row in local_sums.items():
                for name in clique_share(a, deg, block, outside, *clique_size(cat)):
                    row[name, 0] -= 1
            for v in bits(block):
                for x in bits(a[v] & five & ~block):
                    ports[x] = v
        for row in local_sums.values():
            check(freeze(row) in allowed[cat], "row missing from enumeration " + cat)
            tested += 1
        for x, v in ports.items():
            t = (a[x] & block).bit_count() - 1
            rows = defaultdict(lambda: defaultdict(int))
            for s in sets:
                outside = s & ~(block | 1 << x)
                d = power[s] - power[outside]
                edge(rows[outside], ("00", "10", "21")[t], d, full_state(a, s, v), full_state(a, s, x))
                if not s & block:
                    rows[outside][clique_share(a, deg, block, s, *clique_size(cat), x)[0], d] += 1
            for row in rows.values():
                check(freeze(row) in allowed["port"], "port missing from enumeration " + cat)
                tested += 1
    # Six inequalities, evaluated directly at both ends and the middle of four bins.
    evaluated = 0
    values = []
    for i in (0, 5, 10, 15):
        left, right = endpoints(cert, i)
        for t in (0, 1, 2):
            values.append((Q(2 * i + t, 32), {k: (2 - t) * left[k] + t * right[k] for k in left}))
    for x in bits(six):
        r = (a[x] & five).bit_count()
        if not r:
            continue
        budget = "F%d%d" % (r, (a[x] & six).bit_count())
        region = 1 << x | a[x]
        sums = defaultdict(lambda: defaultdict(int))
        for s in sets:
            outside = s & ~region
            d = power[s] - power[outside]
            row = sums[outside]
            row[budget, d] += 2
            if s >> x & 1 and a[x] & s:
                row["target", d - 1] -= (a[x] & s).bit_count()
            for v in bits(a[x] & five):
                for name, sign in receipt(a, deg, s, v, x):
                    row[name + ":" + cats[v], d] -= 2 * sign
        for row in {freeze(row) for row in sums.values()}:
            for mu, val in values:
                check(sum(val[n] * c * mu**d for n, d, c in row) >= 0, "six inequality on a graph")
                evaluated += 1
    return dict(n=len(a), D=D, I=I, S=surplus, rows=tested, six=evaluated, cats=sorted(seen))


# ---------------------------------------------------------------------------


def seam_faults(cert, raw5, extra, rows6, allowed):
    """Every planted defect must be rejected for the intended reason."""
    from copy import deepcopy

    names = cert["seam"]["names"]
    den = cert["base"]["scale"]
    done = []

    def plant(edits, i, part, reason):
        bad = deepcopy(cert)
        for name, change in edits.items():
            for side in range(2):
                v = bad["seam"]["weights"][i][side]
                j = names.index(name)
                v[j] = change(v[j])
        rejected(lambda: seam_bin(bad, i, raw5, extra, rows6, (part,)), reason)
        done.append(reason)

    cats = seam_categories(raw5)
    plant({"Vo2_1_2": lambda x: x - den // 20}, 7, 1, "seam five Bernstein")
    plant({"Vx_2": lambda x: x - den // 20}, 3, 1, "seam five Bernstein")
    plant({"Vd1_1": lambda x: x - den // 20}, 11, 1, "seam five Bernstein")
    plant({"Vc0_5": lambda x: x - den // 20}, 0, 1, "seam five Bernstein")
    # With every transfer removed the separate five budgets must fail.
    off = {"%s:%s" % (f, c): (lambda x: 0) for f in FUNCTIONALS for c in cats}
    plant(off, 15, 1, "seam five Bernstein")
    plant({"F60": lambda x: x - den // 10}, 15, 2, "six floor")
    plant({"F24": lambda x: x - den // 10}, 7, 2, "seam six Bernstein")
    plant({"F11": lambda x: x - den // 10}, 0, 2, "seam six Bernstein")
    plant({"mx": lambda x: x - den // 10}, 4, 2, "envelope")
    plant({"PVo0_0_1_01": lambda x: -1}, 4, 1, "seam sign")
    plant({"W0_1": lambda x: x + den}, 4, 1, "low-port height")
    bad = deepcopy(cert)
    for w in bad["seam"]["weights"]:
        for side in w:
            side[names.index("Vc0_5")] += den // 100
    rejected(lambda: seam_integrals(bad, cats), "seam five integral")
    bad = deepcopy(cert)
    for w in bad["seam"]["weights"]:
        for side in w:
            side[names.index("F60")] += den // 50
    rejected(lambda: seam_integrals(bad, cats), "seam six integral")
    bad = deepcopy(cert)
    bad["seam"]["weights"][0][0][0] = True
    rejected(lambda: endpoints(bad, 0), "seam integer")
    # Deleting a generated row must be noticed by the graph oracle.
    a = oracle_graphs()[0]
    cat = next(c for c, _, _ in classify(a)[3] if c[0] == "V")
    rejected(
        lambda: oracle(cert, {k: v for k, v in allowed.items() if k != cat} | {cat: set()}, 0, a),
        "row missing from enumeration",
    )
    return len(done) + 4


def no_number(_):
    raise RuntimeError("non-integer JSON")


def unique(pairs):
    value = dict(pairs)
    check(len(pairs) == len(value), "duplicate JSON key")
    return value


def parse(data):
    return json.loads(data, parse_float=no_number, parse_constant=no_number, object_pairs_hook=unique)


def worker(task, pipe):
    pipe.send(task())
    pipe.close()


def run_parallel(tasks):
    """Run independent checks in separate processes. A failed check fails the whole program."""
    context = get_context("fork")
    waiting = list(tasks)[::-1]
    active = {}
    results = {}
    limit = max(1, min(16, cpu_count() or 1))
    while waiting or active:
        while waiting and len(active) < limit:
            key = waiting.pop()
            receive, send = context.Pipe(False)
            process = context.Process(target=worker, args=(tasks[key], send))
            process.start()
            send.close()
            active[receive] = key, process
        for receive in wait(list(active)):
            key, process = active.pop(receive)
            try:
                results[key] = receive.recv()
            except EOFError:
                raise RuntimeError("check failed: " + str(key)) from None
            process.join()
            check(process.exitcode == 0, "check failed: " + str(key))
    check(set(results) == set(tasks), "missing check")
    return results


def main():
    data = Path(__file__).with_name("cert_456_full.json").read_bytes()
    cert = parse(data)
    check(type(cert) is dict and set(cert) == {"base", "seam"}, "top keys")
    base, seam = cert["base"], cert["seam"]
    check(set(seam) == {"names", "weights"} and len(seam["weights"]) == BINS, "seam keys")
    check(all(type(w) is list and len(w) == 2 for w in seam["weights"]), "seam endpoints")
    check([len(list(graphs(i))) for i in range(6)] == [1, 1, 2, 4, 11, 34], "graph orbits")
    check(len(list(parts(list(range(5))))) == 52, "Bell number")
    auxiliary_checks()
    raw = list(raw_rows())
    six, subclasses = sixth_rows()
    raw5, counts = seam_rows()
    extra = sorted({freeze(row) for row in shared_six_rows()})
    rows6 = seam_six_rows()
    check(counts == EXPECTED_ROWS, "seam row coverage " + str(counts))
    check((len(extra), len(rows6)) == EXPECTED_OTHER, "seam six coverage %d %d" % (len(extra), len(rows6)))
    check(seam["names"] == seam_names(raw5), "seam columns")
    categories = seam_categories(raw5)
    fives, sixes = seam_integrals(cert, categories)
    graphs_ = oracle_graphs()
    allowed = reference_rows(raw + extra, raw5)
    tasks = {}
    tasks["faults"] = partial(seam_faults, cert, raw5, extra, rows6, allowed)
    tasks["base"] = partial(check_certificate, raw, base)
    tasks["base faults"] = partial(tests, raw, base, six, subclasses)
    tasks["base six"] = partial(sixth_bounds, six, subclasses)
    tasks["ports"] = port_oracle
    tasks["examples"] = seam_examples
    tasks["interface"] = interface
    tasks["exponent"] = witness
    tasks["stress"] = graph_checks
    for i, a in enumerate(graphs_):
        tasks["oracle", i] = partial(oracle, cert, allowed, i, a)
    for i in range(BINS):
        tasks["bin", i] = partial(seam_bin, cert, i, raw5, extra, rows6)
    done = run_parallel(tasks)
    bins = [done["bin", i] for i in range(BINS)]
    checked = [done["oracle", i] for i in range(len(graphs_))]
    top5 = max(fives, key=lambda c: (fives[c], c))
    top6 = max(sixes, key=lambda c: (sixes[c], c))
    bound = max(Q(done["base"]["maximum"]), fives[top5], sixes[top6] / 2, Q(done["base six"]["charged_per_unit"]))
    check(bound < LIMIT < Q(17328, 100000) < LOG_LOWER, "final bound")
    result = dict(
        theorem="degrees in {4,5,6}, no K6 component, S=n5+2n6>0: D4^4 < 2^S i^4",
        bound_per_surplus_unit=str(bound),
        bound_ceiling_1e8=-(-bound.numerator * 10**8 // bound.denominator),
        limit=str(LIMIT),
        log2_over_4_lower=str(LOG_LOWER),
        seam=dict(
            rows=counts,
            categories=len(categories),
            five_max=[top5, str(fives[top5])],
            six_max=["%d fives, %d sixes" % top6, str(sixes[top6] / 2)],
            five_coefficients=sum(b["five"][1] for b in bins),
            shared_six_rows=len(extra),
            shared_six_coefficients=sum(b["shared"][1] for b in bins),
            six_rows=len(rows6),
            six_coefficients=sum(b["six"][1] for b in bins),
            minimum_scaled=[min(b[k][0] for b in bins) for k in ("five", "shared", "six")],
            faults_rejected=done["faults"],
        ),
        oracle=dict(
            graphs=len(checked),
            five_rows=sum(c["rows"] for c in checked),
            six_evaluations=sum(c["six"] for c in checked),
            categories=sorted({x for c in checked for x in c["cats"]}),
            counts=[[c["n"], c["S"], c["D"], c["I"]] for c in checked],
        ),
        base=done["base"],
        base_six=done["base six"],
        base_faults_rejected=done["base faults"],
        ports=done["ports"],
        examples=done["examples"],
        interface=done["interface"],
        vertex_exponent_counterexample=done["exponent"],
        stress=done["stress"],
        certificate_sha256=sha256(data).hexdigest(),
    )
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
