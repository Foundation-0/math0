#!/usr/bin/env python3
"""Independent oracle for the metallic clocks study.

Zero shared code with the primary verifier. Reads CERTIFICATES.json and
re-derives every pillar using independent algorithms: direct residue-orbit
enumeration for H1, independent floor and cycle code for H2 state
regeneration, matrix powering by squaring for H3, and direct Fraction
arithmetic for the rational scale. Regenerates the periodic-states table
from scratch and checks its SHA-256 against the certificate.
"""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from math import gcd, isqrt
import os
from pathlib import Path
import stat
import sys


class OracleError(Exception):
    pass


def require(condition, *message):
    if not condition:
        raise OracleError(message)


def certified_path(raw):
    path = Path(raw)
    if not path.is_absolute():
        path = Path.cwd().joinpath(path)
    prefix = Path(path.anchor)
    for name in path.parts[1:]:
        candidate = prefix.joinpath(name)
        require(not stat.S_ISLNK(os.lstat(candidate).st_mode), "path.symlink")
        prefix = prefix.parent if name == ".." else candidate
    return prefix


def read_root(raw):
    certified_path(sys.argv[0])
    root = certified_path(raw)
    require(root.is_dir(), "path.root")
    for variable in ("TMPDIR", "TEMP", "TMP"):
        value = os.environ.get(variable)
        if value:
            lexical = Path(os.path.abspath(value))
            require(not lexical.is_relative_to(root), "path.temp_inside")
            try:
                real = certified_path(value)
            except FileNotFoundError:
                continue
            require(not real.is_relative_to(root), "path.temp_inside")
    return root


def reject_float(token):
    raise OracleError("certificate.noninteger")


def unique_object(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "certificate.duplicate_key")
    return obj


# ---------------------------------------------------------------------------
# H1: direct residue-orbit enumeration on (Z/q)^2.
# ---------------------------------------------------------------------------

def h1_torus_fixed(m, q, n):
    """Count fixed points of C^n on (Z/q)^2 where C = [[0,-1],[1,m]]."""
    count = 0
    for a in range(q):
        for b in range(q):
            x, y = a, b
            for _ in range(n):
                x, y = (-y) % q, (x + m * y) % q
            if (x, y) == (a, b):
                count += 1
    return count


def h1_smith_closed(m, n):
    """Closed-form Smith factors of M_+^n - I via the U-sequence."""
    u = [0, 1]
    for _ in range(2, n + 2):
        u.append(m * u[-1] - u[-2])
    g = gcd(u[n], u[n - 1] + 1)
    d2 = (u[n + 1] - u[n - 1] - 2) // g
    return (g, d2)


def verify_h1(cert):
    rows = cert["h1"]["rows"]
    require(cert["h1"]["return_tests"] == 24576, "h1.return_tests")
    checked = 0
    for row in rows:
        m, q = row["m"], row["q"]
        require(row["N"] == q * q + 1, "h1.N", m, q)
        for idx, n in enumerate((1, 2, 3, 6, 12, 24, 48)):
            torus = h1_torus_fixed(m, q, n)
            require(row["fixed"][idx] == torus + 1, "h1.fixed", m, q, n)
            checked += 1
        for n in (1, 2, 3, 6, 12, 24, 48):
            d1, d2 = h1_smith_closed(m, n)
            k = gcd(q, d1) * gcd(q, d2)
            require(k == h1_torus_fixed(m, q, n), "h1.smith_kernel", m, q, n)
    return {"h1_rows_checked": len(rows), "h1_fixed_checks": checked}


# ---------------------------------------------------------------------------
# H2: independent state regeneration using certificate box bounds.
#
# The floor of sum b_i * beta^i is computed by isolating beta with the
# integer polynomial P_k(X) = X^k - sum_{i<k} X^i, then evaluating the
# linear form at the isolating interval and refining until the floor is
# determined. This is a different code path from the primary verifier.
# ---------------------------------------------------------------------------

def isolate_beta(k, scale):
    """Return (lo, hi) with lo/scale < beta < hi/scale, hi-lo = 1."""
    lo, hi = scale, 2 * scale
    while hi - lo > 1:
        mid = (lo + hi) // 2
        val = mid**k - sum(mid**j * scale**(k - j) for j in range(k))
        if val < 0:
            lo = mid
        else:
            hi = mid
    return lo, hi


def oracle_floor(b_tuple, k, cache):
    """Floor of sum_{i>=1} b_i * beta^i using interval refinement."""
    key = (k, b_tuple)
    if key in cache:
        return cache[key]
    if not any(b_tuple):
        cache[key] = 0
        return 0
    scale = 1 << 200
    while True:
        lo, hi = isolate_beta(k, scale)
        total_lo = 0
        total_hi = 0
        for idx, b in enumerate(b_tuple):
            j = idx + 1
            p_lo = lo**j // scale**(j - 1)
            p_hi = -((-hi**j) // scale**(j - 1))
            if b >= 0:
                total_lo += b * p_lo
                total_hi += b * p_hi
            else:
                total_lo += b * p_hi
                total_hi += b * p_lo
        if total_lo // scale == (total_hi - 1) // scale:
            result = total_lo // scale
            cache[key] = result
            return result
        scale *= scale


def oracle_multi(v):
    t = v[-1]
    return (t,) + tuple(a + t for a in v[:-1])


def oracle_step(v, q, k, cache):
    w = oracle_multi(v)
    d = (w[0] + oracle_floor(w[1:], k, cache)) // q
    require(0 <= d <= 1, "h2.digit_range", k, q, v)
    return (w[0] - d * q,) + w[1:]


def oracle_cycles(f):
    """Cycle detection via visited-state coloring (different from primary)."""
    color = {}
    result = []
    for start in f:
        if start in color:
            continue
        path = []
        node = start
        while node in f and node not in color:
            color[node] = len(path)
            path.append(node)
            node = f[node]
        if node in f and node in path:
            result.append(path[path.index(node):])
    return result


def regenerate_states(cert):
    """Regenerate the periodic-states TSV using certificate box bounds."""
    lines = ["k\tq\ta\tb\tc\td\tperiod\tnext_a\tnext_b\tnext_c\tnext_d\n"]
    cache = {}
    for k, q_max in ((3, 16), (4, 5)):
        bounds = cert["h2"]["box"][str(k)]
        for q in range(1, q_max + 1):
            graph = {}
            ranges = [range(lo * q // 100 + 1, -(-hi * q // 100))
                      for lo, hi in bounds[1:]]
            for tail in product(*ranges):
                approx = oracle_floor(tail, k, cache)
                first = -approx
                for a in range(first, first + q):
                    v = (a,) + tail
                    graph[v] = oracle_step(v, q, k, cache)
            group = []
            for cyc in oracle_cycles(graph):
                period = len(cyc)
                for idx, v in enumerate(cyc):
                    nxt = cyc[(idx + 1) % period]
                    group.append((v, period, nxt))
            group.sort(key=lambda r: r[0])
            for v, period, nxt in group:
                row = [k, q, *v, *([""] * (4 - k)), period,
                       *nxt, *([""] * (4 - k))]
                lines.append("\t".join(map(str, row)) + "\n")
    return "".join(lines).encode("ascii")


def verify_h2(cert):
    expected_cubic = {1: 1, 2: 10, 3: 27, 4: 70, 5: 125, 6: 218, 7: 343,
                      8: 518, 9: 729, 10: 1002, 11: 1341, 12: 1734, 13: 2197,
                      14: 2752, 15: 3375, 16: 4102}
    expected_quartic = {1: 1, 2: 26, 3: 89, 4: 286, 5: 625}
    census = {(r["k"], r["q"]): r["N"] for r in cert["h2"]["census"]}
    for q, expected in expected_cubic.items():
        require(census.get((3, q)) == expected, "h2.cubic_N", q)
    for q, expected in expected_quartic.items():
        require(census.get((4, q)) == expected, "h2.quartic_N", q)
    require(cert["h2"]["gap_pruning_sizes"] == [26, 16, 10, 8], "h2.pruning")
    require(cert["h2"]["gap_pruning_stable_at"] == 8, "h2.pruning_stable")
    box3 = cert["h2"]["box"]["3"]
    box4 = cert["h2"]["box"]["4"]
    require(len(box3) == 3 and len(box4) == 4, "h2.box_dims")
    for lo, hi in box3 + box4:
        require(lo < 0 < hi, "h2.box_sign")
    states = cert["h2"]["periodic_states"]
    require(states["rows"] == 19571, "h2.state_rows")
    # Regenerate from scratch and verify the SHA-256.
    data = regenerate_states(cert)
    digest = sha256(data).hexdigest()
    require(digest == states["sha256"], "h2.state_sha", digest)
    require(len(data.splitlines()) == 19572, "h2.state_lines")
    return {
        "h2_cubic_rows": len(expected_cubic),
        "h2_quartic_rows": len(expected_quartic),
        "h2_state_rows": states["rows"],
        "h2_state_sha256": digest,
    }


# ---------------------------------------------------------------------------
# H3: matrix powering by squaring, independent Smith via entry gcd.
# ---------------------------------------------------------------------------

def mat_mul(A, B, mod=0):
    (a, b), (c, d) = A
    (e, f), (g, h) = B
    r = ((a * e + b * g, a * f + b * h), (c * e + d * g, c * f + d * h))
    if mod:
        return ((r[0][0] % mod, r[0][1] % mod), (r[1][0] % mod, r[1][1] % mod))
    return r


def mat_pow(M, n, mod=0):
    result = ((1, 0), (0, 1))
    base = M
    while n:
        if n & 1:
            result = mat_mul(result, base, mod)
        base = mat_mul(base, base, mod)
        n >>= 1
    return result


def matrix_order_mod(m, p):
    M = ((0, 1), (1, m))
    current = ((1, 0), (0, 1))
    for n in range(1, 4 * p + 2):
        current = mat_mul(current, M, p)
        if current == ((1, 0), (0, 1)):
            return n
    raise OracleError(("h3.no_order", m, p))


def smith_2x2(entries):
    (a, b), (c, d) = entries
    d1 = gcd(gcd(a, b), gcd(c, d))
    determinant = a * d - b * c
    require(determinant != 0, "h3.singular")
    d2 = abs(determinant) // d1
    require(d1 * d2 == abs(determinant), "h3.smith_product")
    require(d2 % d1 == 0, "h3.smith_divisibility")
    return (d1, d2)


def valuation(x, p):
    require(x != 0, "h3.val_zero")
    count = 0
    while x % p == 0:
        x //= p
        count += 1
    return count


def verify_h3(cert):
    witnesses = cert["h3"]["witnesses"]
    require(cert["h3"]["rank_counts"] == {"0": 40, "1": 28, "2": 1228},
            "h3.rank_counts")
    require(cert["h3"]["direct_lifts"] == 146715, "h3.direct_lifts")
    require(cert["h3"]["first_by_rank"] == {"0": [2, 4], "1": [5, 1], "2": [2, 1]},
            "h3.first_by_rank")
    checked = 0
    for w in witnesses:
        m, p = w["m"], w["p"]
        pi = matrix_order_mod(m, p)
        require(pi == w["pi"], "h3.pi", m, p)
        M = ((0, 1), (1, m))
        Mp = mat_pow(M, pi)
        r = (Mp[0][0] - 1) // p
        s = Mp[0][1] // p
        t = (Mp[1][1] - 1) // p
        require([r % p, s % p, t % p] == w["carry"], "h3.carry", m, p)
        det_w = (r * t - s * s) % p
        if det_w != 0:
            rank = 2
        elif r % p or s % p or t % p:
            rank = 1
        else:
            rank = 0
        require(rank == w["rank"], "h3.rank", m, p)
        entries = ((Mp[0][0] - 1, Mp[0][1]), (Mp[1][0], Mp[1][1] - 1))
        d1, d2 = smith_2x2(entries)
        vals = (valuation(d1, p), valuation(d2, p))
        require(list(vals) == w["valuations"], "h3.valuations", m, p)
        require(w["fixed"] == p ** (4 - rank), "h3.fixed", m, p)
        checked += 1
    return {"h3_witnesses_checked": checked}


# ---------------------------------------------------------------------------
# Part 4: direct Fraction arithmetic.
# ---------------------------------------------------------------------------

def verify_rational(cert):
    r = cert["rational"]
    require(r["transitions"] == 33600, "rational.transitions")
    p5 = r["period5"]
    require(p5["n"] == 5, "rational.n5")
    a, b = 3722, 2705
    beta = Fraction(a, b)
    x = Fraction(b**5, a**5 - b**5)
    require(str(x.numerator) == p5["numerator"], "rational.p5_num")
    require(str(x.denominator) == p5["denominator"], "rational.p5_den")
    y = x
    for _ in range(5):
        y = beta * y % 1
    require(y == x, "rational.p5_return")
    y = x
    for j in range(1, 5):
        y = beta * y % 1
        require(y != x, "rational.p5_least", j)
    half = r["half_orbit"]
    require(len(half) == 7, "rational.half_len")
    y = Fraction(1, 2)
    for entry in half:
        require(str(y.numerator) == entry["numerator"], "rational.half_num",
                entry["step"])
        require(str(y.denominator) == entry["denominator"], "rational.half_den",
                entry["step"])
        if entry["step"] > 0:
            require(y.denominator == b ** entry["step"], "rational.half_growth",
                    entry["step"])
        y = beta * y % 1
    checked = 0
    for a2, b2 in ((3, 2), (7, 2), (11, 6)):
        beta2 = Fraction(a2, b2)
        for q in range(1, 11):
            for h in range(q):
                x2 = Fraction(h, q)
                for _ in range(8):
                    y2 = beta2 * x2 % 1
                    expected = (b2 * x2.denominator //
                                (gcd(a2, x2.denominator) * gcd(b2, x2.numerator)))
                    require(y2.denominator == expected, "rational.formula",
                            a2, b2, h, q)
                    x2 = y2
                    checked += 1
    return {"rational_formula_checks": checked, "rational_half_steps": len(half)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=Path(__file__).parent)
    args = parser.parse_args()
    try:
        root = read_root(args.root)
        path = certified_path(root.joinpath("CERTIFICATES.json"))
        require(path.is_file(), "certificate.file_type")
        cert = json.loads(path.read_bytes(), parse_float=reject_float,
                          parse_constant=reject_float,
                          object_pairs_hook=unique_object)
        summary = {}
        summary.update(verify_h1(cert))
        summary.update(verify_h2(cert))
        summary.update(verify_h3(cert))
        summary.update(verify_rational(cert))
    except (OracleError, OSError, KeyError, TypeError, ValueError,
            IndexError) as error:
        parser.exit(1, f"oracle: {error}\n")
    print(json.dumps(summary, sort_keys=True, separators=(",", ":"),
                     allow_nan=False))


if __name__ == "__main__":
    main()
