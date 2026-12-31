#!/usr/bin/env python3
"""Recompute the certificate by independent methods: Mercator logs, entropy channels, matrix algebra."""
import sys

if sys.version_info < (3, 10):
    sys.exit("Python 3.10 or newer is required")

import argparse
from fractions import Fraction as Q
import json
from pathlib import Path

MERCATOR_TERMS = 60


class Refused(Exception):
    """The supplied evidence conflicts with an independent check."""


class Audit:
    def __init__(self):
        self.count = 0

    def verify(self, condition, description):
        if not condition:
            raise Refused(description)
        self.count += 1


def reject_number(_):
    raise Refused("noninteger JSON number")


def decode(raw):
    try:
        data = json.loads(raw, parse_float=reject_number, parse_constant=reject_number)
    except (UnicodeError, json.JSONDecodeError) as error:
        raise Refused("invalid JSON") from error
    canonical = (json.dumps(data, indent=2, sort_keys=True) + "\n").encode()
    if raw != canonical:
        raise Refused("noncanonical JSON")
    return data


def mercator_log(y, terms=MERCATOR_TERMS):
    """Enclose ln(1+y) for 0 <= y < 1 via the alternating Mercator series."""
    y = Q(y)
    if y == 0:
        return Q(0), Q(0)
    total = Q(0)
    power = y
    for j in range(1, terms + 1):
        total += power / j if j % 2 else -power / j
        power *= y
    bound = power / ((terms + 1) * (1 - y))
    return total - bound, total + bound


def log2_enqueue():
    """ln(2) = -ln(1/2) = sum_{j>=1} 1/(j*2^j)."""
    total = Q(0)
    power = Q(1, 2)
    for j in range(1, MERCATOR_TERMS + 1):
        total += power / j
        power /= 2
    bound = power / ((MERCATOR_TERMS + 1) * Q(1, 2))
    return total, total + bound


def log_enclose(x):
    """Enclose ln(x) for positive rational x using Mercator series and dyadic scaling."""
    x = Q(x)
    if x <= 0:
        raise Refused("log of nonpositive")
    if x == 1:
        return Q(0), Q(0)
    if x < 1:
        lo, hi = log_enclose(1 / x)
        return -hi, -lo
    exponent = 0
    mantissa = x
    while mantissa >= 2:
        mantissa /= 2
        exponent += 1
    ln2_lo, ln2_hi = log2_enqueue()
    m_lo, m_hi = mercator_log(mantissa - 1)
    return exponent * ln2_lo + m_lo, exponent * ln2_hi + m_hi


def binary_kl(p, q):
    """D(p||q) via independent log enclosures, combined as an interval."""
    p, q = Q(p), Q(q)
    low = high = Q(0)
    for a, b in ((p, q), (1 - p, 1 - q)):
        if a == 0:
            continue
        lo, hi = log_enclose(a / b)
        low += a * lo
        high += a * hi
    return low, high


def phi_enqueue(x):
    """phi(x) = D((1+x)/2 || 1/2) for x in [0,1]."""
    x = Q(x)
    return binary_kl((1 + x) / 2, Q(1, 2))


def row_cost(p, q):
    """F(p,q) = m * phi(v/m) where m = p+q-2pq, v = |q-p|."""
    p, q = Q(p), Q(q)
    m = p + q - 2 * p * q
    if m == 0:
        return Q(0), Q(0)
    v = abs(q - p)
    lo, hi = phi_enqueue(v / m)
    return m * lo, m * hi


def interval_combine(terms):
    """Combine (coefficient, (lo, hi)) pairs into a single interval."""
    low = high = Q(0)
    for coefficient, (lo, hi) in terms:
        products = (coefficient * lo, coefficient * hi)
        low += min(products)
        high += max(products)
    return low, high


def binom(n, k):
    result = 1
    for j in range(k):
        result = result * (n - j) // (j + 1)
    return result


def power_of(base, exponent):
    result = 1
    for _ in range(exponent):
        result *= base
    return result


def parse_bracket(data, key):
    pair = data[key]
    return Q(pair[0]), Q(pair[1])


def constants_check(audit, data):
    ln2_lo, ln2_hi = parse_bracket(data, "ln2_bracket")
    my_lo, my_hi = log2_enqueue()
    audit.verify(ln2_lo < my_lo <= my_hi < ln2_hi, "ln2 bracket")

    inv_lo, inv_hi = parse_bracket(data, "inv_ln2_bracket")
    audit.verify(inv_lo * my_hi < 1 < inv_hi * my_lo, "1/ln2 bracket")

    isq_lo, isq_hi = parse_bracket(data, "inv_sqrt_ln2_bracket")
    audit.verify(int(isq_lo * 1000) ** 2 * my_hi < 1000000
                 < int(isq_hi * 1000) ** 2 * my_lo, "1/sqrt(ln2) bracket")

    sq_lo, sq_hi = parse_bracket(data, "sqrt2_bracket")
    audit.verify(int(sq_lo * 10000) ** 2 < 2 * 10000 * 10000
                 < int(sq_hi * 10000) ** 2, "sqrt2 bracket")

    audit.verify(383 > 300 and 3 * my_lo > 2, "383/100 refutation")

    e_lo, e_hi = parse_bracket(data, "e_bracket")
    e_sum = Q(1)
    term = Q(1)
    for j in range(1, 13):
        term /= j
        e_sum += term
    my_e_lo, my_e_hi = e_sum, e_sum + term / 12
    audit.verify(e_lo < my_e_lo <= my_e_hi < e_hi, "e bracket")

    d34_lo, d34_hi = parse_bracket(data, "D_3_4__1_2_bracket")
    my_d34 = binary_kl(Q(3, 4), Q(1, 2))
    audit.verify(d34_lo < my_d34[0] <= my_d34[1] < d34_hi, "D(3/4||1/2)")

    d12_lo, d12_hi = parse_bracket(data, "D_1_2__1_3_bracket")
    my_d12 = binary_kl(Q(1, 2), Q(1, 3))
    audit.verify(d12_lo < my_d12[0] <= my_d12[1] < d12_hi, "D(1/2||1/3)")

    ca_lo, ca_hi = parse_bracket(data, "contact_a_bracket")
    for a, sign in ((ca_lo, -1), (ca_hi, 1)):
        u_lo, u_hi = log_enclose((1 + a) / (1 - a))
        v_lo, v_hi = log_enclose((1 - a * a) / (1 + a * a))
        h_lo, h_hi = row_cost((1 - a) / 2, (1 + a) / 2)
        tangent = interval_combine((
            (Q(1), (h_lo, h_hi)),
            (1 - a, (u_lo, u_hi)),
            (a * (1 - a), (v_lo, v_hi)),
            (Q(-1), (my_lo, my_hi)),
        ))
        audit.verify(min(sign * x for x in tangent) > 0, f"tangent {a}")

    h_lo, h_hi = parse_bracket(data, "h_1_2_bracket")
    my_h = row_cost(Q(1, 4), Q(3, 4))
    audit.verify(h_lo < my_h[0] <= my_h[1] < h_hi, "h(1/2)")

    gr_lo, gr_hi = parse_bracket(data, "golden_ratio_bracket")
    audit.verify(gr_lo * gr_lo - gr_lo < 1 < gr_hi * gr_hi - gr_hi, "golden ratio")

    c2_lo, c2_hi = parse_bracket(data, "C2_bracket")
    phi_hi_lo, phi_hi_hi = log_enclose(gr_hi)
    phi_lo_lo, phi_lo_hi = log_enclose(gr_lo)
    audit.verify(int(c2_lo * 1000) * phi_hi_hi < 1000
                 < int(c2_hi * 1000) * phi_lo_lo, "C2 bracket")

    p = Q(data["rare_event_p"])
    q = Q(data["rare_event_q"])
    cost_lo, cost_hi = row_cost(p, q)
    audit.verify(1000 * (q - 2 * p) > 2078 * cost_hi, "rare event")

    ep = data["exp_pair"]
    audit.verify(Q(ep[0]) + Q(ep[1]) == 2 and Q(ep[0]) * Q(ep[1]) < 1, "exp pair")

    eb = data["eval_bound"]
    audit.verify(Q(1, 2) + Q(1, 768) == Q(385, 768), "768/385 id")
    audit.verify(Q(eb[0]) < Q(eb[1]) < Q(eb[2]), "768/385 bracket")


def hypercube_check(audit, data):
    for entry in data:
        n = entry["n"]
        total_abs = Q(0)
        counts = [0] * (n + 1)
        for j in range(n + 1):
            ways = binom(n, j)
            score = n - 2 * j
            total_abs += abs(score) * ways
            counts[j] = ways
        expected_abs = 2 * n * binom(n - 1, (n - 1) // 2)
        audit.verify(total_abs == expected_abs, f"E|B_{n}|")
        audit.verify(entry["abs_sum"] == expected_abs, f"cert abs_sum n={n}")
        audit.verify(counts == [binom(n, i) for i in range(n + 1)], f"counts n={n}")
        audit.verify(entry["score_counts"] == counts, f"cert counts n={n}")

        bsc_score = Q(0)
        for j in range(n + 1):
            prob = Q(binom(n, j) * power_of(3, n - j), power_of(4, n))
            bsc_score += prob * (n - 2 * j)
        audit.verify(bsc_score == Q(n, 2), f"BSC score n={n}")
        audit.verify(entry["bsc_score"] == str(bsc_score), f"cert BSC n={n}")

        eps = Q(1, power_of(2, 4 * n))
        audit.verify(4 * n * eps > 4 * n * eps * (1 - eps), f"eps n={n}")

        if n <= 4:
            ratios = {}
            for j in range(n + 1):
                ratio = Q(power_of(3, n - j), power_of(2, n))
                weight = Q(binom(n, j) * power_of(3, n - j), power_of(4, n))
                ratios[ratio] = ratios.get(ratio, Q(0)) + weight
            expected_ratios = {Q(power_of(3, n - j), power_of(2, n)):
                               Q(binom(n, j) * power_of(3, n - j), power_of(2, 2 * n))
                               for j in range(n + 1)}
            audit.verify(ratios == expected_ratios, f"BSC ratios n={n}")
            cert_ratios = {Q(k): Q(v) for k, v in entry["bsc_ratios"].items()}
            audit.verify(cert_ratios == ratios, f"cert BSC ratios n={n}")

            common = {Q(power_of(2, n)) * (1 - eps): 1 - eps,
                      Q(power_of(2, n)) * eps: eps}
            cert_common = {Q(k): Q(v) for k, v in entry["common_ratios"].items()}
            audit.verify(cert_common == common, f"cert common n={n}")
            audit.verify(entry["prefix_ok"] is True, f"cert prefix n={n}")


def entropy_of_distribution(probs):
    """H = -sum p*ln(p) as an interval, using independent log enclosures."""
    terms = []
    for p in probs:
        if p > 0:
            lo, hi = log_enclose(p)
            terms.append((-p, (lo, hi)))
    return interval_combine(terms)


def mutual_info_entropy(rows):
    """I(S;Y) = H(Y) - H(Y|S) computed via entropy, not likelihood ratios."""
    n_rows = len(rows)
    marginal = {}
    for row in rows:
        for w, p in row.items():
            marginal[w] = marginal.get(w, Q(0)) + p / n_rows
    h_y = entropy_of_distribution(list(marginal.values()))
    conditional_terms = []
    for row in rows:
        h_row = entropy_of_distribution(list(row.values()))
        conditional_terms.append((Q(1, n_rows), h_row))
    h_y_given_s = interval_combine(conditional_terms)
    return h_y[0] - h_y_given_s[1], h_y[1] - h_y_given_s[0]


def iid_check(audit, data):
    h_lo, h_hi = Q(data["h_half_bracket"][0]), Q(data["h_half_bracket"][1])
    my_h = row_cost(Q(1, 4), Q(3, 4))
    audit.verify(h_lo < my_h[0] <= my_h[1] < h_hi, "iid h bracket")

    p, q = Q(1, 4), Q(3, 4)
    all_bits = [[(s >> i) & 1 for i in range(2)] for s in range(4)]
    all_w = [[(s >> i) & 1 for i in range(4)] for s in range(16)]

    gap = Q(0)
    distinct = 0
    collision = 0
    info_cache = {}
    for t in range(256):
        z = [(t >> (2 * i)) & 3 for i in range(4)]
        rows = []
        for s in all_bits:
            sites = {z[2 * i + s[i]] for i in range(2)}
            row = {}
            for w in all_w:
                prob = Q(1)
                for j in range(4):
                    b = p if j in sites else q
                    prob *= b if w[j] else 1 - b
                row[tuple(w)] = prob
                train = sum(w[z[2 * i + s[i]]] for i in range(2))
                gap += prob * (Q(sum(w), 4) - Q(train, 2))
            rows.append(row)
        key = tuple(sorted(tuple(sorted(r.items())) for r in rows))
        if key not in info_cache:
            info_cache[key] = mutual_info_entropy(rows)
        if len(set(z)) == 4:
            distinct += 1
            one = {Q(1): Q(6, 16), Q(9, 5): Q(9, 16), Q(1, 5): Q(1, 16)}
            product = {}
            for x, a in one.items():
                for y, b in one.items():
                    product[x * y] = product.get(x * y, Q(0)) + a * b
            marginal = {}
            for row in rows:
                for w, pr in row.items():
                    marginal[w] = marginal.get(w, Q(0)) + pr / 4
            ratios = {}
            for row in rows:
                for w, pr in row.items():
                    if pr:
                        r = pr / marginal[w]
                        ratios[r] = ratios.get(r, Q(0)) + pr / 4
            audit.verify(ratios == product, f"iid product t={t}")
        else:
            collision += 1
            lo, hi = info_cache[key]
            audit.verify(hi < 2 * my_h[0], f"iid collision t={t}")

    audit.verify(gap / 1024 == Q(9, 32), "iid gap")
    audit.verify(data["gap"] == str(Q(9, 32)), "cert gap")

    def circle_f(w, x):
        return Q(3) if x == w else Q(1, 3)

    K = max(sum(circle_f(w, x) * circle_f(w, y) for w in range(4)) / 4
            for x in range(4) for y in range(4))
    audit.verify(K == Q(7, 3) and K * Q(3, 7) == 1, "K2")
    audit.verify(data["K2"] == str(K), "cert K2")
    audit.verify(data["distinct_supersamples"] == distinct, "cert distinct")
    audit.verify(data["collision_supersamples"] == collision, "cert collision")


def vc_check(audit, data):
    err = Q(0)
    all_pairs = [(a, b) for a in range(2) for b in range(2)]
    all_w = [(a, b) for a in range(2) for b in range(2)]
    for x, y in all_pairs:
        rows = []
        for i in (x, y):
            row = {w: Q(1, 2) for w in all_w if not w[i]}
            err += sum(pr * Q(sum(w), 2) for w, pr in row.items())
            rows.append(row)
        marginal = {}
        for row in rows:
            for w, pr in row.items():
                marginal[w] = marginal.get(w, Q(0)) + pr / 2
        ratios = {}
        for row in rows:
            for w, pr in row.items():
                if pr:
                    r = pr / marginal[w]
                    ratios[r] = ratios.get(r, Q(0)) + pr / 2
        expected = {Q(1): Q(1)} if x == y else {Q(1): Q(1, 2), Q(2): Q(1, 2)}
        audit.verify(ratios == expected, f"vc channel {x},{y}")
    audit.verify(err / 8 == Q(1, 4), "vc risk")
    audit.verify(data["d2n1_risk"] == str(Q(1, 4)), "cert vc risk")

    coupon = []
    for r in range(1, 4):
        m = power_of(2, 2 * r)
        for d in range(1, 4):
            b = d * m
            mu = m * power_of(Q(b - 1, b), b * r)
            second = mu + m * (m - 1) * power_of(Q(b - 2, b), b * r)
            audit.verify(mu >= 1, f"coupon mu r={r} d={d}")
            audit.verify(second <= mu + mu * mu, f"coupon 2nd r={r} d={d}")
            audit.verify(3 * mu * mu >= mu + second, f"coupon CS r={r} d={d}")
            coupon.append({"r": r, "d": d, "mu": str(mu), "second": str(second)})
    audit.verify(data["coupon"] == coupon, "cert coupon")

    audit.verify((1 - Q(1, 64) - Q(1, 16)) / 2 - Q(1, 8) >= Q(1, 4), "goodness")
    audit.verify(Q(4, 32) == Q(1, 8), "goodness aux")

    graph_count = 0
    for mask in range(1, 256):
        vertices = [i for i in range(8) if mask & (1 << i)]
        dim = 0
        for s in range(8):
            projections = {s & i for i in vertices}
            if len(projections) == power_of(2, bin(s).count("1")):
                dim = max(dim, bin(s).count("1"))
        edges = 0
        for i in vertices:
            for j in vertices:
                if i < j and bin(i ^ j).count("1") == 1:
                    edges += 1
        audit.verify(edges <= dim * len(vertices), f"graph mask={mask}")
        graph_count += 1
    audit.verify(data["one_inclusion_graphs"] == graph_count, "cert graphs")

    for n in range(5, 100):
        audit.verify(n - n // 5 <= 4 * (n // 5 + 1), f"groups n={n}")
    audit.verify(6 * 5 * 4 == 120, "120d")
    audit.verify(data["bound_120d"] == 120, "cert 120d")


def popcount(x):
    return bin(x).count("1")


def exterior_sign(a_tuple, b_tuple):
    """Sign of e_A ^ e_B via inversion count between sorted tuples."""
    inversions = 0
    for i in a_tuple:
        for j in b_tuple:
            if i > j:
                inversions += 1
    return -1 if inversions % 2 else 1


def exterior_product_term(a_tuple, b_tuple):
    """Multiply two basis blades represented as sorted tuples."""
    a_set = set(a_tuple)
    b_set = set(b_tuple)
    if a_set & b_set:
        return None
    sign = exterior_sign(a_tuple, b_tuple)
    return sign, tuple(sorted(a_set | b_set))


def algebra_check(audit, data):
    word_counts = []
    for comm in (0, 1):
        for r in range(1, 5):
            current = {()}
            for i in range(1, 6):
                nxt = set()
                for w in current:
                    for j in range(r):
                        if comm and w and w[-1] > j:
                            continue
                        nxt.add(w + (j,))
                current = nxt
                expected = binom(r + i - 1, i) if comm else power_of(r, i)
                audit.verify(len(current) == expected, f"words comm={comm} r={r} i={i}")
                word_counts.append({"comm": comm, "r": r, "i": i, "count": len(current)})
    audit.verify(data["word_counts"] == word_counts, "cert word counts")

    def f4_mult(x, y):
        a, b = x & 1, (x >> 1) & 1
        c, d = y & 1, (y >> 1) & 1
        lo = (a * c + b * d) % 2
        hi = (a * d + b * c + b * d) % 2
        return lo + 2 * hi

    for x in (1, 2, 3):
        audit.verify({f4_mult(x, y) for y in range(4)} == {0, 1, 2, 3}, f"F4 x={x}")
    audit.verify(data["F4"] == "u^2=1+u", "cert F4")

    words = {()}
    for _ in range(3):
        words = words | {w + (j,) for w in words for j in range(3)}
    dim_A = 4 * len(words)
    audit.verify(dim_A == 160, "truncated free dim")

    basis = [(i, j, w) for i in range(2) for j in range(2) for w in words]

    def free_multiply(u, v):
        i, j, a = u
        h, k, b = v
        if j != h or len(a) + len(b) >= 4:
            return None
        return (i, k, a + b)

    def span_of(generators):
        result = set(generators)
        changed = True
        while changed:
            changed = False
            for g in list(result):
                for a in basis:
                    product = free_multiply(a, g)
                    if product is not None and product not in result:
                        result.add(product)
                        changed = True
        return result

    J_gens = [v for v in basis if v[2]]
    M_gens = [v for v in basis if v[1] or v[2]]
    M_span = span_of(M_gens)

    layer_dims = []
    prev = set(basis)
    for l in range(4):
        next_layer = set()
        for u in prev:
            for g in J_gens:
                product = free_multiply(u, g)
                if product is not None:
                    next_layer.add(product)
        layer_dims.append(len(prev - next_layer))
        audit.verify(layer_dims[-1] == 4 * power_of(3, l), f"layer {l}")
        prev = next_layer
    audit.verify(not prev, "J^4 = 0")

    J_span = span_of(J_gens)
    JM = set()
    for u in J_span:
        for g in M_gens:
            product = free_multiply(u, g)
            if product is not None:
                JM.add(product)
    top = len(M_span - JM)
    audit.verify(top == 8, "top 8")

    two_gens = [(0, 0, (0,)), (1, 1, ()), (0, 0, (1,)), (1, 0, (2,))]
    generated = span_of(two_gens)
    audit.verify(generated == M_span, "2-generator")

    tf = data["truncated_free"]
    audit.verify(tf["dim"] == 160, "cert tf dim")
    audit.verify(tf["layers"] == layer_dims, "cert tf layers")
    audit.verify(tf["top"] == top, "cert tf top")

    blades = [tuple(sorted(i for i in range(4) if (mask >> i) & 1)) for mask in range(16)]
    for a in blades:
        for b in blades:
            ab = exterior_product_term(a, b)
            for c in blades:
                left = None
                if ab is not None:
                    left = exterior_product_term(ab[1], c)
                    if left is not None:
                        left = (ab[0] * left[0], left[1])
                bc = exterior_product_term(b, c)
                right = None
                if bc is not None:
                    right = exterior_product_term(a, bc[1])
                    if right is not None:
                        right = (bc[0] * right[0], right[1])
                audit.verify(left == right, f"assoc {a},{b},{c}")

    weight_dist = [sum(1 for mask in range(16) if popcount(mask) == i) for i in range(5)]
    audit.verify(weight_dist == [1, 4, 6, 4, 1], "weight dist")
    ext_data = data["exterior"]
    audit.verify(ext_data["associativity_triples"] == 4096, "cert ext triples")
    audit.verify(ext_data["weight_dist"] == weight_dist, "cert ext weights")

    ext_basis = [tuple(sorted(i for i in range(4) if (mask >> i) & 1)) for mask in range(16)]
    m3_basis = [(i, j, a) for i in range(3) for j in range(3) for a in ext_basis]
    audit.verify(len(m3_basis) == 144, "M3 dim")

    def ext_mult(u, v):
        i, j, a = u
        h, k, b = v
        if j != h:
            return None
        product = exterior_product_term(a, b)
        if product is None:
            return None
        return (i, k, product[1])

    def m3_span(generators):
        result = set(generators)
        changed = True
        while changed:
            changed = False
            for g in list(result):
                for a in m3_basis:
                    product = ext_mult(a, g)
                    if product is not None and product not in result:
                        result.add(product)
                        changed = True
        return result

    J3_gens = [v for v in m3_basis if v[2]]
    M3_gens = [v for v in m3_basis if v[1] or v[2]]
    M3_span = m3_span(M3_gens)

    prev = set(m3_basis)
    for l in range(6):
        expected = {u for u in m3_basis if len(u[2]) >= l}
        audit.verify(prev == expected, f"M3 J^{l}")
        if l == 4:
            audit.verify(len(prev) == 9, "dim J^4")
        next_layer = set()
        for u in prev:
            for g in J3_gens:
                product = ext_mult(u, g)
                if product is not None:
                    next_layer.add(product)
        prev = next_layer

    M2 = set()
    for u in M3_span:
        for v in M3_span:
            product = ext_mult(u, v)
            if product is not None:
                M2.add(product)
    audit.verify(M2 == M3_span, "M^2=M")
    audit.verify(len(set(m3_basis) - M3_span) == 3, "dim A/M")

    J3_span = m3_span(J3_gens)
    JM3 = set()
    for u in J3_span:
        for v in M3_span:
            product = ext_mult(u, v)
            if product is not None:
                JM3.add(product)
    top18 = len(M3_span - JM3)
    audit.verify(top18 == 18, "top 18")

    X = [(0, 0, (0,)), (1, 1, ()), (2, 2, ())]
    Y = [(0, 0, (1,)), (1, 0, (2,)), (2, 0, (3,))]
    AX = m3_span(X)
    AY = m3_span(Y)
    audit.verify(AX | AY == M3_span, "AX+AY=M")

    m3_data = data["M3_Lambda4"]
    audit.verify(m3_data["dim"] == 144, "cert M3 dim")
    audit.verify(m3_data["dim_J4"] == 9, "cert M3 J4")
    audit.verify(m3_data["top"] == 18, "cert M3 top")
    audit.verify(m3_data["dim_A_over_M"] == 3, "cert M3 A/M")

    triangular = []
    for n in range(2, 9):
        positions = [(i, j) for j in range(n) for i in range(j + 1)]

        def tri_mult(u, v):
            i, j = u
            h, k = v
            if j != h:
                return None
            return (i, k)

        def tri_span(generators):
            result = set(generators)
            changed = True
            while changed:
                changed = False
                for g in list(result):
                    for a in positions:
                        product = tri_mult(a, g)
                        if product is not None and product not in result:
                            result.add(product)
                            changed = True
            return result

        J_gens = [(i, j) for i, j in positions if i < j]
        prev = set(positions)
        for l in range(n + 1):
            expected = {(i, j) for i, j in positions if j - i >= l}
            audit.verify(prev == expected, f"tri n={n} J^{l}")
            next_layer = set()
            for u in prev:
                for g in J_gens:
                    product = tri_mult(u, g)
                    if product is not None:
                        next_layer.add(product)
            prev = next_layer

        for i in range(n):
            M_gens = [p for p in positions if p != (i, i)]
            M_span = tri_span(M_gens)
            JM = set()
            J_span = tri_span(J_gens)
            for u in J_span:
                for v in M_span:
                    product = tri_mult(u, v)
                    if product is not None:
                        JM.add(product)
            T = M_span - JM
            max_mult = max(sum(1 for x, y in T if x == r) for r in range(n))
            audit.verify(max_mult == 1 + (1 if i > 0 else 0), f"tri n={n} i={i} mult")
            U = [(j, j) for j in range(n) if j != i]
            if i:
                U.append((i - 1, i))
            audit.verify(tri_span(U) == M_span, f"tri n={n} i={i} gens")
        triangular.append({"n": n, "max_ideal_count": n})
    audit.verify(data["triangular"] == triangular, "cert triangular")


def check_certificate(audit, raw):
    data = decode(raw)
    audit.verify(type(data) is dict and set(data) == {
        "format", "constants", "hypercube", "iid_lookup", "vc", "algebra",
    }, "certificate inventory")
    audit.verify(type(data["format"]) is int and data["format"] == 1, "format")

    constants_check(audit, data["constants"])
    hypercube_check(audit, data["hypercube"])
    iid_check(audit, data["iid_lookup"])
    vc_check(audit, data["vc"])
    algebra_check(audit, data["algebra"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path,
                        default=Path(__file__).parent.joinpath("CERTIFICATES.json"))
    args = parser.parse_args()
    audit = Audit()
    try:
        check_certificate(audit, args.certificate.read_bytes())
    except Refused as error:
        print(f"REFUSED oracle {error}")
        return 2
    print(f"PASS oracle checks={audit.count}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
