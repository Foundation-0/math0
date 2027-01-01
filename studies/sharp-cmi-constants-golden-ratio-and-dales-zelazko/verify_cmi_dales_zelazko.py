#!/usr/bin/env python3
"""Build and check the finite exact certificates for CMI constants and Dales-Zelazko obstructions."""
import sys

if sys.version_info < (3, 10):
    sys.exit("Python 3.10 or newer is required")

import argparse
from fractions import Fraction as F
import json
from pathlib import Path

LOG_TERMS = 40
MAX_LOG_REMAINDER = F(1, 1000)


class Refusal(Exception):
    """A failed mathematical or certificate check."""


class Checks:
    def __init__(self):
        self.count = 0

    def need(self, condition, label):
        if not condition:
            raise Refusal(label)
        self.count += 1


def mul(x, n):
    result = 1
    for _ in range(n):
        result *= x
    return result


def choose(n, k):
    result = 1
    for j in range(1, k + 1):
        result = result * (n + 1 - j) // j
    return result


def lin(*terms):
    low = high = F(0)
    for coefficient, (lo, hi) in terms:
        low += min(coefficient * lo, coefficient * hi)
        high += max(coefficient * lo, coefficient * hi)
    return low, high


def logbox(x, terms=LOG_TERMS):
    x = F(x)
    if x <= 0:
        raise Refusal("log of nonpositive rational")
    z = (x - 1) / (x + 1)
    power = z
    total = F(0)
    for j in range(terms):
        total += 2 * power / (2 * j + 1)
        power *= z * z
    remainder = 2 * abs(power) / ((2 * terms + 1) * (1 - z * z))
    if remainder >= MAX_LOG_REMAINDER:
        raise Refusal(f"logbox enclosure too wide: remainder={remainder}")
    return total - remainder, total + remainder


def kl(p, q=F(1, 2)):
    p, q = F(p), F(q)
    terms = []
    for a, b in ((p, q), (1 - p, 1 - q)):
        if a:
            terms.append((a, logbox(a / b)))
    return lin(*terms)


def cost(p, q):
    m = p + q - 2 * p * q
    if not m:
        return F(0), F(0)
    return lin((m, kl(F(q * (1 - p), m))))


def inside(checks, interval, low, high, label):
    lo, hi = interval
    checks.need(low < lo <= hi < high, label)


def bits(n):
    return [tuple((s >> i) & 1 for i in range(n)) for s in range(1 << n)]


def mass(v, p):
    return mul(p, sum(v)) * mul(1 - p, len(v) - sum(v))


def channel(rows):
    count = len(rows)
    marginal = {}
    for row in rows:
        total = sum(row.values())
        if total != 1:
            raise Refusal("channel row not normalized")
        for w, p in row.items():
            marginal[w] = marginal.get(w, F(0)) + F(p, count)
    terms = {}
    for row in rows:
        for w, p in row.items():
            if p:
                ratio = p / marginal[w]
                terms[ratio] = terms.get(ratio, F(0)) + F(p, count)
    return terms


def info(terms):
    return lin(*[(p, logbox(x)) for x, p in terms.items()])


def weight(x):
    k = 0
    while x:
        k += 1
        x &= x - 1
    return k


def wedge(a, b):
    if a & b:
        return 0, 0
    inversions = 0
    x = a
    while x:
        i = x & -x
        inversions += weight(b & (i - 1))
        x -= i
    return (-1 if inversions % 2 else 1), a | b


def constants_suite(checks):
    """Verify all constant brackets. Returns the claimed brackets for the certificate."""
    L = logbox(2)
    D = 1000000
    ln2_bracket = (F(693147, D), F(693148, D))
    inside(checks, L, *ln2_bracket, "ln2 bracket")

    inv_ln2_bracket = (F(14426, 10000), F(14427, 10000))
    checks.need(inv_ln2_bracket[0] * L[1] < 1 < inv_ln2_bracket[1] * L[0], "1/ln2 bracket")

    inv_sqrt_bracket = (F(1201, 1000), F(1202, 1000))
    checks.need(1201 * 1201 * L[1] < D < 1202 * 1202 * L[0], "1/sqrt(ln2) bracket")

    sqrt2_bracket = (F(14142, 10000), F(14143, 10000))
    checks.need(14142 * 14142 < 2 * 10000 * 10000 < 14143 * 14143, "sqrt2 bracket")

    checks.need(383 > 300 and 3 * L[0] > 2, "383/100 refutation")

    s = t = F(1)
    for j in range(1, 13):
        t /= j
        s += t
    e_interval = (s, s + t / 12)
    e_bracket = (F(2718281, D), F(2718282, D))
    inside(checks, e_interval, *e_bracket, "e bracket")

    d34 = kl(F(3, 4))
    d34_bracket = (F(1308, 10000), F(1309, 10000))
    inside(checks, d34, *d34_bracket, "D(3/4||1/2) bracket")

    d12_13 = kl(F(1, 2), F(1, 3))
    d12_13_bracket = (F(58, 1000), F(59, 1000))
    inside(checks, d12_13, *d12_13_bracket, "D(1/2||1/3) bracket")

    contact_bracket = (F(3, 5), F(61, 100))
    for a, sign in ((contact_bracket[0], -1), (contact_bracket[1], 1)):
        u = logbox((1 + a) / (1 - a))
        v = logbox((1 - a * a) / (1 + a * a))
        h = cost((1 - a) / 2, (1 + a) / 2)
        tangent = lin((1, h), (1 - a, u), (a * (1 - a), v), (-1, L))
        checks.need(min(sign * x for x in tangent) > 0, f"tangent sign at {a}")

    h_half = cost(F(1, 4), F(3, 4))
    h_bracket = (F(23, 100), F(231, 1000))
    inside(checks, h_half, *h_bracket, "h(1/2) bracket")

    gr_bracket = (F(1618033, D), F(1618034, D))
    lo, hi = gr_bracket
    checks.need(lo * lo - lo < 1 < hi * hi - hi, "golden ratio bracket")

    c2_bracket = (F(2078, 1000), F(2079, 1000))
    checks.need(2078 * logbox(hi)[1] < 1000 < 2079 * logbox(lo)[0], "C2 bracket")

    p, q = F(382, 100000000), F(1618, 100000000)
    checks.need(1000 * (q - 2 * p) > 2078 * cost(p, q)[1], "rare-event witness")

    checks.need(F(3, 2) + F(1, 2) == 2 and F(3, 2) * F(1, 2) < 1, "exponential pair")
    checks.need(F(1, 2) + F(1, 64 * 12) == F(385, 768), "768/385 identity")
    checks.need(F(3, 2) < F(768, 385) < 2, "768/385 bracket")

    return {
        "ln2_bracket": [str(ln2_bracket[0]), str(ln2_bracket[1])],
        "e_bracket": [str(e_bracket[0]), str(e_bracket[1])],
        "sqrt2_bracket": [str(sqrt2_bracket[0]), str(sqrt2_bracket[1])],
        "inv_ln2_bracket": [str(inv_ln2_bracket[0]), str(inv_ln2_bracket[1])],
        "inv_sqrt_ln2_bracket": [str(inv_sqrt_bracket[0]), str(inv_sqrt_bracket[1])],
        "C2_bracket": [str(c2_bracket[0]), str(c2_bracket[1])],
        "D_3_4__1_2_bracket": [str(d34_bracket[0]), str(d34_bracket[1])],
        "D_1_2__1_3_bracket": [str(d12_13_bracket[0]), str(d12_13_bracket[1])],
        "h_1_2_bracket": [str(h_bracket[0]), str(h_bracket[1])],
        "contact_a_bracket": [str(contact_bracket[0]), str(contact_bracket[1])],
        "golden_ratio_bracket": [str(gr_bracket[0]), str(gr_bracket[1])],
        "rare_event_p": str(p),
        "rare_event_q": str(q),
        "exp_pair": ["3/2", "1/2"],
        "eval_bound": ["3/2", "768/385", "2"],
    }


def hypercube_suite(checks):
    records = []
    for n in range(1, 8):
        B = bits(n)
        scores = sorted((n - 2 * sum(v) for v in B), reverse=True)
        expected_abs_sum = 2 * n * choose(n - 1, (n - 1) // 2)
        checks.need(sum(map(abs, scores)) == expected_abs_sum, f"E|B_{n}| formula")
        counts = [scores.count(n - 2 * i) for i in range(n + 1)]
        checks.need(counts == [choose(n, i) for i in range(n + 1)], f"score distribution n={n}")

        law = [mass(v, F(1, 4)) for v in B]
        checks.need(sum(law) == 1, f"BSC law sums to 1 n={n}")
        expected_score = sum(p * s for p, s in zip(law, (n - 2 * sum(v) for v in B)))
        checks.need(expected_score == F(n, 2), f"BSC expected score n={n}")

        eps = F(1, 1 << (4 * n))
        checks.need(4 * n * eps > 4 * n * eps * (1 - eps), f"common-sign epsilon n={n}")

        entry = {"n": n, "abs_sum": expected_abs_sum,
                 "score_counts": counts, "bsc_score": str(expected_score)}

        if n <= 4:
            rows = [{w: mass(tuple(x ^ y for x, y in zip(s, w)), F(1, 4))
                     for w in B} for s in B]
            ratios = channel(rows)
            expected_ratios = {F(mul(3, n - j), 1 << n): choose(n, j) * F(mul(3, n - j), 1 << (2 * n))
                               for j in range(n + 1)}
            checks.need(ratios == expected_ratios, f"BSC ratios n={n}")
            entry["bsc_ratios"] = {str(k): str(v) for k, v in sorted(ratios.items())}

            common = [{s: 1 - eps, tuple(1 - x for x in s): eps} for s in B]
            common_ratios = channel(common)
            checks.need(common_ratios == {len(B) * (1 - eps): 1 - eps, len(B) * eps: eps},
                        f"common-sign ratios n={n}")
            entry["common_ratios"] = {str(k): str(v) for k, v in sorted(common_ratios.items())}

            for r in range(n + 1):
                rows = [{s[:r]: F(1)} for s in B]
                prefix_ratios = channel(rows)
                checks.need(prefix_ratios == {1 << r: 1}, f"prefix ratios n={n} r={r}")
            entry["prefix_ok"] = True

        records.append(entry)
    return records


def iid_suite(checks):
    p, q = F(1, 4), F(3, 4)
    h = cost(p, q)
    inside(checks, h, F(23, 100), F(231, 1000), "iid h(1/2) bracket")

    B, W = bits(2), bits(4)
    cache = {}
    gap = F(0)
    distinct_count = 0
    collision_count = 0
    for t in range(256):
        z = [(t >> (2 * i)) & 3 for i in range(4)]
        rows = []
        for s in B:
            sites = {z[2 * i + s[i]] for i in range(2)}
            row = {}
            for w in W:
                prob = F(1)
                for j in range(4):
                    b = p if j in sites else q
                    prob *= b if w[j] else 1 - b
                row[w] = prob
                train_sum = sum(w[z[2 * i + s[i]]] for i in range(2))
                gap += prob * (F(sum(w), 4) - F(train_sum, 2))
            rows.append(row)
        terms = channel(rows)
        key = tuple(sorted(terms.items()))
        if key not in cache:
            cache[key] = info(terms)
        if len(set(z)) == 4:
            distinct_count += 1
            one = {F(1): F(6, 16), F(9, 5): F(9, 16), F(1, 5): F(1, 16)}
            both = {}
            for x, a in one.items():
                for y, b in one.items():
                    both[x * y] = both.get(x * y, F(0)) + a * b
            checks.need(terms == both, f"iid distinct product t={t}")
        else:
            collision_count += 1
            checks.need(cache[key][1] < 2 * h[0], f"iid collision info t={t}")

    checks.need(gap / (256 * 4) == F(9, 32), "iid gap 9/32")

    def f(w, x):
        return 3 if x == w else F(1, 3)

    K = max(sum(f(w, x) * f(w, y) for w in range(4)) * F(1, 4)
            for x in range(4) for y in range(4))
    checks.need(K == F(7, 3) and K * F(3, 7) == 1, "K2 = 7/3")

    return {
        "h_half_bracket": ["23/100", "231/1000"],
        "gap": str(F(9, 32)),
        "K2": str(K),
        "distinct_supersamples": distinct_count,
        "collision_supersamples": collision_count,
    }


def vc_suite(checks):
    err = F(0)
    for x, y in bits(2):
        rows = []
        for i in (x, y):
            row = {w: F(1, 2) for w in bits(2) if not w[i]}
            err += sum(p * F(sum(w), 2) for w, p in row.items())
            rows.append(row)
        expected = {1: 1} if x == y else {1: F(1, 2), 2: F(1, 2)}
        checks.need(channel(rows) == expected, f"vc d=2 channel {x},{y}")
    checks.need(err / 8 == F(1, 4), "vc d=2 n=1 risk 1/4")

    coupon_records = []
    for r in range(1, 4):
        m = 1 << (2 * r)
        for d in range(1, 4):
            b = d * m
            mu = m * mul(F(b - 1, b), b * r)
            second = mu + m * (m - 1) * mul(F(b - 2, b), b * r)
            checks.need(mu >= 1, f"coupon mu>=1 r={r} d={d}")
            checks.need(second <= mu + mu * mu, f"coupon second moment r={r} d={d}")
            checks.need(3 * mu * mu >= mu + second, f"coupon CS bound r={r} d={d}")
            coupon_records.append({"r": r, "d": d, "mu": str(mu), "second": str(second)})

    checks.need((1 - F(1, 64) - F(1, 16)) / 2 - F(1, 8) >= F(1, 4), "goodness bound")
    checks.need(F(4, 32) == F(1, 8), "goodness auxiliary")

    graph_count = 0
    for mask in range(1, 256):
        V = [i for i in range(8) if mask & (1 << i)]
        dim = max(weight(s) for s in range(8)
                  if len({s & i for i in V}) == 1 << weight(s))
        edges = sum(weight(i ^ j) == 1 for i in V for j in V if i < j)
        checks.need(edges <= dim * len(V), f"one-inclusion mask={mask}")
        graph_count += 1

    for n in range(5, 100):
        checks.need(n - n // 5 <= 4 * (n // 5 + 1), f"balanced groups n={n}")
    checks.need(6 * 5 * 4 == 120, "120d constant")

    return {
        "d2n1_risk": str(F(1, 4)),
        "d2n1_info": "ln2/4",
        "coupon": coupon_records,
        "one_inclusion_graphs": graph_count,
        "bound_120d": 120,
    }


def algebra_suite(checks):
    records = {}

    word_counts = []
    for comm in (0, 1):
        for r in range(1, 5):
            words = {()}
            for i in range(1, 6):
                words = {w + (j,) for w in words for j in range(r)
                         if not comm or not w or w[-1] <= j}
                expected = choose(r + i - 1, i) if comm else mul(r, i)
                checks.need(len(words) == expected, f"word count comm={comm} r={r} i={i}")
                word_counts.append({"comm": comm, "r": r, "i": i, "count": len(words)})
    records["word_counts"] = word_counts

    def prod4(x, y):
        a, b = x & 1, x >> 1
        c, d = y & 1, y >> 1
        return ((a * c + b * d) & 1) + 2 * ((a * d + b * c + b * d) & 1)

    for x in (1, 2, 3):
        checks.need({prod4(x, y) for y in range(4)} == set(range(4)), f"F4 field x={x}")
    records["F4"] = "u^2=1+u"

    W = {()}
    for _ in range(3):
        W |= {w + (j,) for w in W for j in range(3)}
    A = {(i, j, w) for i in range(2) for j in range(2) for w in W}
    J = {v for v in A if v[2]}
    M = {v for v in A if v[1] or v[2]}

    def times_free(X, Y):
        return {(i, k, a + b) for i, j, a in X for h, k, b in Y
                if j == h and len(a) + len(b) < 4}

    P = A
    layer_dims = []
    for l in range(4):
        Q = times_free(P, J)
        layer_dim = len(P - Q)
        checks.need(layer_dim == 4 * mul(3, l), f"truncated free layer {l}")
        layer_dims.append(layer_dim)
        P = Q
    checks.need(not P and len(A) == 160, "truncated free dim 160")
    top_dim = len(M - times_free(J, M))
    checks.need(top_dim == 8, "truncated free top 8")
    gen_set = {(0, 0, (0,)), (1, 1, ()), (0, 0, (1,)), (1, 0, (2,))}
    checks.need(times_free(A, gen_set) == M, "truncated free 2-generator")
    records["truncated_free"] = {"dim": 160, "layers": layer_dims, "top": top_dim}

    E = range(16)
    for a in E:
        for b in E:
            s, u = wedge(a, b)
            for c in E:
                t, v = wedge(b, c)
                i, x = wedge(u, c)
                j, y = wedge(a, v)
                checks.need(s * i == t * j and (not s * i or x == y),
                            f"exterior associativity {a},{b},{c}")
    weight_dist = [sum(weight(a) == i for a in E) for i in range(5)]
    checks.need(weight_dist == [1, 4, 6, 4, 1], "exterior weight distribution")
    records["exterior"] = {"associativity_triples": 16 ** 3, "weight_dist": weight_dist}

    R = range(3)
    A3 = {(i, j, a) for i in R for j in R for a in E}
    J3 = {u for u in A3 if u[2]}
    M3 = {u for u in A3 if u[1] or u[2]}

    def times_ext(X, Y):
        return {(i, k, a | b) for i, j, a in X for h, k, b in Y
                if j == h and not a & b}

    P = A3
    for l in range(6):
        checks.need(P == {u for u in A3 if weight(u[2]) >= l}, f"M3 Lambda4 J^{l}")
        if l == 4:
            checks.need(len(P) == 9, "M3 Lambda4 dim J^4 = 9")
        P = times_ext(P, J3)
    checks.need(times_ext(M3, M3) == M3, "M3 Lambda4 M^2=M")
    checks.need(len(A3 - M3) == 3, "M3 Lambda4 dim A/M = 3")
    top18 = len(M3 - times_ext(J3, M3))
    checks.need(top18 == 18, "M3 Lambda4 top 18")
    X = {(0, 0, 1), (1, 1, 0), (2, 2, 0)}
    Y = {(0, 0, 2), (1, 0, 4), (2, 0, 8)}
    checks.need(times_ext(A3, X) | times_ext(A3, Y) == M3, "M3 Lambda4 AX+AY=M")
    records["M3_Lambda4"] = {"dim": 144, "dim_J4": 9, "top": 18, "dim_A_over_M": 3}

    triangular = []
    for n in range(2, 9):
        A_t = {(i, j) for j in range(n) for i in range(j + 1)}
        J_t = {(i, j) for i, j in A_t if i < j}

        def times_tri(X, Y):
            return {(i, k) for i, j in X for h, k in Y if j == h}

        P = A_t
        for l in range(n + 1):
            checks.need(P == {(i, j) for i, j in A_t if j - i >= l}, f"triangular n={n} J^{l}")
            P = times_tri(P, J_t)
        for i in range(n):
            M_t = A_t - {(i, i)}
            T = M_t - times_tri(J_t, M_t)
            max_mult = max(sum(x == r for x, y in T) for r in range(n))
            checks.need(max_mult == 1 + (i > 0), f"triangular n={n} i={i} top multiplicity")
            U = {(j, j) for j in range(n) if j != i}
            gens = U | ({(i - 1, i)} if i else set())
            checks.need(times_tri(A_t, gens) == M_t, f"triangular n={n} i={i} generators")
        triangular.append({"n": n, "max_ideal_count": n})
    records["triangular"] = triangular

    return records


def rational_tree(value):
    if isinstance(value, F):
        return str(value)
    if isinstance(value, dict):
        return {key: rational_tree(item) for key, item in value.items()}
    if isinstance(value, (tuple, list)):
        return [rational_tree(item) for item in value]
    return value


def encode(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def build_certificate(checks):
    return {
        "format": 1,
        "constants": rational_tree(constants_suite(checks)),
        "hypercube": rational_tree(hypercube_suite(checks)),
        "iid_lookup": rational_tree(iid_suite(checks)),
        "vc": rational_tree(vc_suite(checks)),
        "algebra": rational_tree(algebra_suite(checks)),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check-math", action="store_true",
                      help="run the mathematical checks without the stored certificate")
    parser.add_argument("--certificate", type=Path,
                        default=Path(__file__).parent.joinpath("CERTIFICATES.json"))
    args = parser.parse_args()
    checks = Checks()
    try:
        if args.check_math:
            constants_suite(checks)
            hypercube_suite(checks)
            iid_suite(checks)
            vc_suite(checks)
            algebra_suite(checks)
        else:
            blob = encode(build_certificate(checks))
            if args.write:
                args.certificate.write_bytes(blob)
            else:
                checks.need(args.certificate.read_bytes() == blob, "certificate bytes")
    except Refusal as error:
        print(f"REFUSED primary {error}")
        return 2
    print(f"PASS primary checks={checks.count}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
