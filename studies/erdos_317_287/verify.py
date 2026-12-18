"""Run from this directory with python3 -I -B verify.py."""

import json
import runpy
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import comb, isqrt, lcm, prod
from pathlib import Path
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parent


def load(name):
    return SimpleNamespace(**runpy.run_path(str(ROOT / (name + ".py"))))


s, g, o, c, it = map(load, ("signed", "gaps", "oracle", "chains", "intervals"))
tallies = {"checks": 0, "crosschecks": 0}


def check(ok, label, independent=False):
    if not ok:
        raise AssertionError(label)
    tallies["checks"] += 1
    tallies["crosschecks"] += int(independent)


def rational_value(word):
    if not set(word) <= {-1, 0, 1}:
        raise AssertionError("non-ternary word")
    return sum((Fraction(v, i) for i, v in enumerate(word, 1) if v), Fraction())


def check_signed():
    # Rebuild the attainable rationals without a prime test or a lifting step.
    for n in range(1, 12):
        scale = lcm(*range(1, n + 1))
        radius = sum((1 if i <= isqrt(n) else -1) * (scale // i)
                     for i in range(1, n + 1))
        possible = o.values(n)
        for u in range(-radius, radius + 1):
            target = Fraction(u, scale)
            word = s.signed(n, u)
            check((word is not None) == (target in possible), (n, u), True)
            if word is not None:
                check(len(word) == n and rational_value(word) == target, (n, u), True)
    for y in range(2, 50):
        scale = lcm(*range(1, y + 1))
        check(scale >= 2**(y - 1), y)
        sample = range(-scale // 2, scale // 2 + 1) if y <= 8 else (
            -scale // 2, -1, 0, 1, scale // 3, scale // 2)
        for u in sample:
            word = s.smooth(y, u)
            check(len(word) == y*y and rational_value(word) == Fraction(u, scale)
                  and all(scale % j == 0 for j, v in enumerate(word, 1) if v), (y, u), True)
    for u in range(127):
        terms = s._top(127, 64, u)
        check(len(set(map(abs, terms))) == len(terms)
              and all(1 <= abs(t) <= 64 for t in terms)
              and sum(pow(t, -1, 127) for t in terms) % 127 == u, u, True)
    for n in (15, 32, 64, 99, 201, 256, 625, 1024, 2000):
        scale = lcm(*range(1, n + 1))
        for j in range(6, min(n, 20) + 1):
            for sign in (-1, 1):
                u = sign * (scale // j)
                check(rational_value(s.signed(n, u)) == Fraction(u, scale), (n, u), True)


def initial():
    primes = list(it.prime_range(2, 2000))
    check(primes == [m for m in range(2, 2001) if o._prime(m)], "sieve", True)
    events = dict(it.changes(2000))
    scale = 1
    small = []
    weak = []
    model = {}
    for n in range(1, 2001):
        scale *= events.get(n, 1)
        check(scale == lcm(*range(1, n + 1)), ("event", n), True)
        top = [p for p in primes if n < 2 * p <= 2 * n]
        first = next((p for p in top if scale // p % p not in (1, p-1)), None)
        check(first == o.first_failure(n), ("residue", n), True)
        if first is None:
            word = s.signed(n, 1)
            check(rational_value(word) == Fraction(1, scale), n, True)
            small.append([n, list(word)])
        if not any(isqrt(n) < scale // p % p < p - isqrt(n) for p in top):
            weak.append(n)
        if n in (4, 10, 100, 2000):
            model[n] = str(prod(Fraction(min(p, 2), p) for p in top))
    check([row[0] for row in small] == [1, 2, 3, 4], "unit numerators")
    check(weak == [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 27, 28], "distance")
    return {"equality_words": small, "independent_uniform_residue_null": model,
            "sqrt_test_inconclusive_to_2000": weak}


def check_layers():
    cases = 0
    for p in (2, 3, 5, 7):
        for a in range(2, 14):
            for length in range(1, 10):
                b = a + length - 1
                support = o.single(a, b, p)
                for m in range(a, b + 1):
                    check((m in support) == g.layer(a, b, p, [m]), (a, b, m, p), True)
                if length > 5:
                    continue
                for labels in product((-1, 0, 1), repeat=length):
                    yes = {a+i for i, v in enumerate(labels) if v > 0}
                    no = {a+i for i, v in enumerate(labels) if v < 0}
                    actual = o.peak(a, b, p, yes, no) is not None
                    check(actual == g.layer(a, b, p, yes, no), (a, p, labels), True)
                    cases += 1
    for a, b, p, forced in [(9, 18, 3, {9, 15, 18}), (6, 19, 3, {6, 15, 19})]:
        check(g.layer(a, b, p, forced) == (o.peak(a, b, p, forced, ()) is not None),
              ("lower carry", a), True)
    for b in range(2, 37):
        for a in range(2, b + 1):
            check(g.propagate(a, b) is None, ("propagation", a, b))
    check(rational_value((0, 1, 1, 0, 0, 1)) == 1, "gap three witness")
    raw, reduced = {}, {}
    for k in range(1, 9):
        raw[k] = g.exceptions(k, reduced=False)
        reduced[k] = g.exceptions(k, reduced=True)
        check(set(reduced[k]) == o.bad(k), ("subset factors", k), True)
    check(max(raw[5]) == 137 and raw[2] == [2, 3] and reduced[2] == [3], "depths")
    survivors = g.small_sieve()
    check(list(map(len, survivors)) == [11369, 0], "two depth comparison")
    return {"forced_patterns": cases, "cleared_factors": raw,
            "reduced_factors": reduced, "b_6_to_20000_survivors": list(map(len, survivors))}


def determinant():
    # Minimum guaranteed valuation for each band, partitioning nonzero
    # residues by sign. The zero class costs h squared.
    bounds = []
    for slots in (1, 3):
        costs = [row[0]**2 + sum(comb(v, 2) for v in row[1:])
                 for row in product(range(6), repeat=slots + 1) if sum(row) == 5]
        bounds.append(min(costs))
    check(bounds == [7, 2], "five-record valuations")
    check(sum(j * (2*j + 1) for j in range(5)) == 70, "telescoping")
    return bounds


def check_chain():
    raw = (ROOT / "pairs.json").read_bytes()
    rows = json.loads(raw)
    end = 20000
    for row in rows["two"]:
        end = c.extend(end, c.small(row))
        check(end == row[2], row)
    check(end == o.certify_chain(rows["two"]) and end > 10**11, "small links", True)
    small_end = end
    for row in rows["powers"]:
        interval = c.large(row)
        check(interval == o.big_pair(*row), row, True)
        end = c.extend(end, interval)
    check(end > 10**1090, "terminal bound")
    return {"sha256": sha256(raw).hexdigest(), "two_rows": len(rows["two"]),
            "through_depth_two": small_end, "power_rows": len(rows["powers"]),
            "through_depth_five": end}


def main():
    check_signed()
    result = {"initial": initial(), "layers": check_layers(),
              "determinant": determinant(), "mutants": load("mutations").run(ROOT)}
    rows = it.bands()
    upper = 2_000_000_000
    for start, end, p, q, total in rows:
        check(end == upper and end < 2*p and p < q < start
              and all(o._prime(t) for t in (start, p, q)), ("band", end), True)
        check(total == o.count_changes(end) - o.count_changes(start - 1),
              ("count", end), True)
        upper = start - 1
    check(upper <= 2000, "overlap")
    result["bands"] = rows
    result["constant_intervals"] = sum(row[4] for row in rows)
    result["chain"] = check_chain()
    result["checks_total"] = (tallies["checks"] + result["constant_intervals"]
                              + len(result["mutants"]))
    result["crosschecks"] = tallies["crosschecks"]
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
