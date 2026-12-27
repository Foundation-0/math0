"""Check all bounds from integer certificates, independent of the search and LP solver."""

import csv
import json
from fractions import Fraction
from itertools import combinations
from math import comb, factorial
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data"
EVIDENCE = ROOT / "evidence"
LOWER = {44: 2498, 45: 2619, 46: 2708, 47: 2786, 53: 4333}


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def read(path):
    return json.loads(path.read_text(encoding="ascii"))


def test_code(n, m, previous):
    raw = (DATA / f"code{n}.txt").read_bytes()
    check(len(raw) == (n + 1) * m and raw.endswith(b"\n"), "file size or newline")
    words = []
    for s in raw[:-1].split(b"\n"):
        check(len(s) == n and not set(s) - {48, 49}, "binary alphabet or width")
        x = int(s, 2)
        check(x.bit_count() == 7, "word weight")
        words.append(x)
    check(len(set(words)) == len(words) == m and m > previous, "cardinality")
    freq = [0] * 15
    for x, y in combinations(words, 2):
        dist = (x ^ y).bit_count()
        if dist < 8:
            raise ValueError((n, x, y, "distance", dist))
        freq[dist] += 1
    check(freq[8] and sum(freq[8::2]) == comb(m, 2), "pair histogram")
    print(n, m, comb(m, 2), *freq[8::2])
    return sum(freq)


def counting():
    bounds = {}
    for n, d, w, m, method, t in read(DATA / "counting.json")["rows"]:
        key = n, d, w
        check(key not in bounds and d % 2 == 0 and n >= w >= d // 2, key)

        def cap(j, n=n, d=d, w=w):
            if 2 * (w - j) < d:
                return 1
            return bounds[n - j, d, w - j]

        if method == "disjoint":
            check(t == 0 and 2 * w == d and m == n // w, key)
        elif method == "shorten":
            check(t == 0 and m == n * cap(1) // w, key)
        else:
            check(method == "deficit" and 2 <= t <= w, key)
            q, D = divmod(n * cap(1), w)
            check(D > 0 and m == q - 1, key)
            for j in range(1, t):
                check(cap(j) * (w - j) == (n - j) * cap(j + 1), (key, "capacity", j))
            # Every deficient t-set is contained in the at most D deficient points.
            needed = Fraction(D * comb(w - 1, t - 1), t)
            available = comb(D, t) * cap(t)
            check(needed > available, (key, needed, available))
            print(
                "deficit", *key, "level", t, "required", needed, "available", available
            )
        bounds[key] = m
    return bounds


def balanced(size, n, w):
    q, r = divmod(size * w, n)
    return (n - r) * comb(q, 2) + r * comb(q + 1, 2)


def group_caps(rows):
    result = {}
    for name, n, u, v, z, b, rule, prev in rows:
        check(name not in result and 0 <= u <= n and 0 <= z <= v and b > 0, name)
        if rule == "moment":
            r = b + 1
            # A larger family has a subfamily of size r.
            check(
                prev is None
                and balanced(r, n, u) + balanced(r, v, z) > comb(r, 2) * (u + z - 5),
                name,
            )
        elif rule == "base":
            check(prev is None and u + z < 5 and b == 1, name)
        else:
            p, q, s, t, m = result[prev]
            if rule == "reverse":
                check((p, q, s, t, m) == (v, z, n, u, b), name)
            else:
                check(rule in ("one", "zero"), name)
                bit = int(rule == "one")
                check((p, q, s, t) == (n - 1, u - bit, v, z), name)
                check(b == n * m // (u if bit else n - u), name)
        result[name] = n, u, v, z, b
    return result


def eigenvalue(n, w, j, i):
    # Evaluate the normalized Johnson eigenvalue by an alternating binomial sum.
    numerator = sum(
        (-1) ** s * comb(j, s) * comb(w - j, i - s) * comb(n - w - j, i - s)
        for s in range(min(i, j) + 1)
    )
    return Fraction(numerator, comb(w, i) * comb(n - w, i))


def duals():
    data = read(DATA / "duals.json")
    groups = group_caps(data["groups"])
    bounds = {}
    for cert in data["certificates"]:
        n, w, m = cert["n"], cert["w"], cert["m"]
        r, fee, coeff = cert["constant"], cert["fee"], cert["coeff"]
        check(
            2 * w <= n and 5 <= w and 0 < len(coeff) <= w and r > 0 and fee >= 0, cert
        )
        check(all(type(x) is int and x >= 0 for x in coeff), cert)
        a, b, c, d, cap = groups[cert["group"]]
        check((a, b, c, d) == (w, w - 5, n - w, 5), cert)

        def poly(i, n=n, w=w, r=r, coeff=coeff):
            # K_j(0) is the product of two falling factorials.
            return r + sum(
                x
                * comb(w, j)
                * comb(n - w, j)
                * factorial(j) ** 2
                * eigenvalue(n, w, j, i)
                for j, x in enumerate(coeff, 1)
            )

        check(poly(0) == cert["diag"], cert)
        for i in range(5, w + 1):
            check(poly(i) <= (fee if i == 5 else 0), (cert, i))
        ratio = (poly(0) + fee * cap) / r
        check(
            m == ratio.numerator // ratio.denominator and (n, 10, w) not in bounds, cert
        )
        print("dual", n, 10, w, "neighbours", cap, "ratio", ratio, "floor", m)
        bounds[n, 10, w] = m
    check(len(bounds) == 7, "dual count")
    bounds[34, 10, 8] = 34 * bounds[33, 10, 7] // 8
    return bounds


def main():
    table = read(EVIDENCE / "table.json")
    cells = {(n, d, w): (lo, hi) for n, d, w, lo, hi in table["rows"]}
    check(len(cells) == len(table["rows"]) == 748, "table coverage")
    targets = {k: hi for k, (_, hi) in cells.items() if hi is not None}
    check(len(targets) == 719, "upper count")
    with (EVIDENCE / "scan.csv").open(encoding="ascii") as f:
        scan = list(csv.DictReader(f))
    improved = {}
    unseen = set(targets)
    for row in scan:
        key = tuple(int(row[x]) for x in ("n", "d", "w"))
        unseen.remove(key)
        old, new = int(row["table_upper"]), int(row["minimum"])
        check(old == targets[key] and new >= cells[key][0], key)
        if new < old:
            improved[key] = new
    check(not unseen, "missing cells")
    counted = counting()
    lp = duals()
    proofs = {k: v for k, v in counted.items() if k in targets and v < targets[k]}
    check(not proofs.keys() & lp.keys(), "overlap")
    proofs.update(lp)
    check(proofs == improved and len(proofs) == 18, "scan and proofs differ")
    for key, val in sorted(proofs.items()):
        n, d, w = key
        module = "Spectral" if key in lp else "Upper"
        annotation = "Result" if key in lp else "UpperBound"
        source = (ROOT / "lean" / f"{module}.lean").read_text()
        label = f"A{n}_{d}_{w}"
        args = f"{n} {w} {val}" if key in lp else f"{n} {d} {w} {val}"
        check(f"theorem {label} : {annotation} {args} :=" in source, label)
        print("upper", *key, targets[key], "to", val, module + "." + label)
    check(
        {p.name for p in DATA.glob("code*.txt")} == {f"code{n}.txt" for n in LOWER},
        "files",
    )
    print("n words pairs d8 d10 d12 d14")
    total = 0
    for n, m in LOWER.items():
        old = cells[n, 8, 7][0]
        total += test_code(n, m, old)
        check(
            f"theorem A{n}_8_7 : {old} < {m} ∧ Witness {n} {m} N{n}.code"
            in (ROOT / "lean/Lower.lean").read_text(),
            "Lean cardinality",
        )
    print("verified", len(proofs), "upper bounds and", len(LOWER), "lower bounds")
    print(sum(LOWER.values()), "words", total, "pairs")


if __name__ == "__main__":
    main()
