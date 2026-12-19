"""Read the published witnesses independently of their constructor."""

import json
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from math import comb, gcd, isqrt, prod
from pathlib import Path

DATA = Path(__file__).resolve().parent / "data"


class Invalid(ValueError):
    """A claimed identity or a coverage condition failed."""


def require(test, law):
    if not test:
        raise Invalid(law)


def integers(value):
    if isinstance(value, dict):
        for child in value.values():
            integers(child)
    elif isinstance(value, list):
        for child in value:
            integers(child)
    else:
        require(value is None or type(value) is int, "non-integer witness")


def distinct_keys(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate key")
    return obj


def records(name):
    items = json.loads((DATA / name).read_bytes(), object_pairs_hook=distinct_keys)
    integers(items)
    return items


def table(name, header):
    titles, *rows = (DATA / name).read_text(encoding="ascii").splitlines()
    require(titles.split("\t") == header.split(), "column names")
    return [tuple(map(int, row.split("\t"))) for row in rows]


def check_period(d, cycle):
    require(set(cycle) == {"D", "a0", "states", "block"} and cycle["D"] == d, "period index")
    root, states, block = cycle["a0"], cycle["states"], cycle["block"]
    require(root > 0 and root**2 < d < (root + 1)**2, "integer part")
    length = len(block)
    require(0 < length == len(states), "period length")
    require(len(set(map(tuple, states))) == length, "minimal period")
    require(block[-1] == 2 * root and block[:-1] == block[-2::-1], "palindrome")
    require(states[-1] == [root, 1], "terminal state")

    # Check the transition out of the last state too, back to state 1.
    m, b, a = 0, 1, root
    for i in [*range(length), 0]:
        n, c = states[i]
        require(n == b * a - m and b * c == d - n * n and c > 0, "complete quotient")
        m, b, a = n, c, block[i]
        require(a > 0 and 0 <= a * b - m and
                (a * b - m)**2 < d < ((a + 1) * b - m)**2, "quotient floor")
        require((b == 1) == (i == length - 1), "first return")
    return length


def positive(a, b, d):
    """Decide a + b sqrt(d) > 0, squaring only same-sign magnitudes."""
    if b > 0:
        return a >= 0 or d * b * b > a * a
    return a > 0 and a * a > d * b * b


def worse(d, u, v, p, q):
    # Difference of the squared second-kind errors.
    return positive(u*u - p*p + d*(v*v - q*q), 2*(p*q - u*v), d)


def check_competitors(d, rows, counts):
    denominators = [row[4] for row in rows]
    require(denominators[-1] > 256, "competitor range")
    for v in range(1, 257):
        # At a repeated initial denominator take the later convergent.
        k = bisect_right(denominators, v) - 1
        p, q = rows[k][3:5]
        floor = isqrt(d * v * v)
        for u in (floor, floor + 1):
            if (u, v) != (p, q):
                require(worse(d, u, v, p, q), "best approximation")
                counts["competitors"] += 1


def check_steps(d, cycle, rows, counts):
    block = cycle["block"]
    length = len(block)
    require(len(rows) == 48 and 2 * length <= len(rows), "convergent coverage")
    prev, older = (1, 0), (0, 1)
    hits = []
    for i, (radicand, k, a, p, q, det, norm) in enumerate(rows):
        require((radicand, k) == (d, i), "step index")
        require(a == (cycle["a0"] if not k else block[(k-1) % length]), "coefficient")
        r, s = prev
        require((p - a*r, q - a*s) == older, "matrix step")
        require(det == p*s - r*q == (-1 if k % 2 == 0 else 1), "determinant")
        require(gcd(p, q) == 1 and p > 0 and q > 0, "primitive fraction")
        require(norm == p*p - d*q*q, "norm")
        require(norm * det > 0 and norm**2 < 4*d, "bracket and quadratic bound")
        require(norm == det * cycle["states"][k % length][1], "complete quotient norm")
        require((abs(norm) == 1) == ((k + 1) % length == 0), "unit index")

        # Together with determinant and opposite signs these are the hypotheses
        # of the adjacent-basis proof for all denominators below q_next.
        if k:
            require(q > s or (k == 1 and q == s == 1), "denominator growth")
            require(worse(d, r, s, p, q), "error descent")
            x, y = p*r + d*q*s, p*s + q*r
            require(x*x - d*y*y == norm * rows[k-1][6], "composition")
            counts["adjacent products"] += 1
        hits.append(positive(1 - 5*q*q*(p*p + d*q*q), 10*p*q**3, d))
        if k >= 2:
            require(any(hits[-3:]), "Hurwitz triple")
            counts["Hurwitz triples"] += 1
        older, prev = prev, (p, q)
        counts["convergents"] += 1
    check_competitors(d, rows, counts)


def power(d, x, y, n):
    """Separate even and odd terms of the binomial expansion."""
    terms = [comb(n, k) * x**(n-k) * y**k * d**(k//2) for k in range(n+1)]
    return [sum(terms[::2]), sum(terms[1::2])]


def check_pell(d, length, rows, unit, counts):
    require(set(unit) == {"D", "factors", "obstructions", "positive", "negative", "powers"}
            and unit["D"] == d, "Pell index")
    factors = unit["factors"]
    require(sorted(factors) == factors and prod(factors) == d and
            all(p >= 2 and all(p % j for j in range(2, isqrt(p)+1)) for p in factors),
            "factorisation")
    bad = sorted(p for p in set(factors) if p % 4 == 3)
    require(bad == unit["obstructions"], "obstruction list")
    for p in bad:
        require(all((x*x + 1) % p for x in range(p)), "quadratic non-residue")
        counts["obstructing (D, prime) pairs"] += 1
    if d % 4 == 0:
        require(length % 2 == 0 and all((x*x + 1) % 4 for x in range(4)), "modulo four")
    if bad:
        require(length % 2 == 0, "modular obstruction")
        counts["modular exclusions"] += 1
    elif length % 2 == 0:
        counts["converse counterexamples"] += 1
        if d % 4:
            require(d == 34, "unexpected case without either modular obstruction")
            counts["survive both modular tests"] += 1

    for sign, key in [(1, "positive"), (-1, "negative")]:
        first = next((r for r in rows if r[6] == sign), None)
        if sign == -1 and length % 2 == 0:
            require(unit[key] is None and first is None, "even period")
            counts["negative exclusions"] += 1
            continue
        index = length * (2 if sign > 0 and length % 2 else 1) - 1
        require(first is not None and first[1] == index and
                unit[key] == list(first[3:5]), "fundamental solution")
        x, y = unit[key]
        require(x*x - d*y*y == sign and min(x, y) > 0, "fundamental norm")
        counts[key] += 1

    x, y = unit["negative"] or unit["positive"]
    epsilon = (-1)**length
    require(len(unit["powers"]) == 8, "power count")
    r, s = 1, 0
    for n, (u, v) in enumerate(unit["powers"], 1):
        require([u, v] == power(d, x, y, n), "binomial power")
        require((u, v) == (x*r + d*y*s, x*s + y*r), "unit composition")
        require(u*u - d*v*v == epsilon**n, "power norm")
        require((epsilon*(x*u - d*y*v), epsilon*(x*v - y*u)) == (r, s), "unit inverse")
        counts["unit powers"] += 1
        r, s = u, v

    if d == 34:
        require(length == 4 and factors == [2, 17] and not bad and unit["negative"] is None
                and unit["positive"] == [35, 6], "D=34 counterexample")
    if d == 61:
        require(unit["negative"] == [29718, 3805] and
                unit["positive"] == [1766319049, 226153980], "D=61")
    if d == 109:
        require(unit["positive"] == [158070671986249, 15140424455100], "D=109")


def check_golden(rows, counts):
    require(len(rows) == 128, "golden coverage")
    r, s = 1, 0
    for i, (k, p, q, cassini, num, ld, ud) in enumerate(rows, 1):
        require(i == k and (p-q, q) == (s, r), "Fibonacci step")
        require(p*p - p*q - q*q == cassini == (-1)**k, "Cassini")
        # Bound 2q² / ((2p-q)q + q² sqrt(5)) by consecutive denominators.
        t = (2*p-q)*q
        require(num == 2*q*q and ld == ud+1 and 0 < ud-t and
                (ud-t)**2 < 5*q**4 < (ld-t)**2, "golden enclosure")
        low, high = Fraction(num, ld), Fraction(num, ud)
        require((5*high**2 < 1 if k % 2 == 0 else 5*low**2 > 1), "golden alternation")
        radius = Fraction(1, q*q)
        require(5*max(0, high-radius)**2 < 1 < 5*(low+radius)**2, "golden limit")
        counts["Cassini enclosures"] += 1
        r, s = p, q


def verify():
    periods, units = records("periods.json"), records("pell.json")
    steps = table("convergents.tsv", "D k a p q determinant norm")
    ns = [d for d in range(2, 121) if isqrt(d)**2 != d]
    require(len(ns) == len(periods) == len(units) == 110 and len(steps) == 48*len(ns),
            "radicand coverage")
    counts = Counter()
    for i, d in enumerate(ns):
        cycle = periods[i]
        length = check_period(d, cycle)
        counts["periods"] += 1
        rows = steps[48*i:48*(i+1)]
        check_steps(d, cycle, rows, counts)
        check_pell(d, length, rows, units[i], counts)
    check_golden(table("golden.tsv", "k p q cassini numerator lower_den upper_den"), counts)
    print(", ".join(f"{key}={value}" for key, value in sorted(counts.items())))


if __name__ == "__main__":
    try:
        verify()
    except Invalid as error:
        raise SystemExit(f"rejected: {error}") from None
