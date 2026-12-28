"""Builds `data/certificates.json`.

Accepted certificates come from direct searches and expansions written here, not from the
checker. The expected verdict of every tampered or malformed entry is stated by hand.
"""

import json
from math import isqrt
from pathlib import Path

TARGET = Path(__file__).resolve().parent.parent / "data" / "certificates.json"
SHOWCASE = (2, 3, 5, 6, 7, 10, 11, 13, 14, 17, 19, 21, 29, 41, 46, 53, 61)


def convergent(quotients):
    """Evaluate a finite continued fraction from the last quotient backwards."""
    num, den = 1, 0
    for t in reversed(quotients):
        num, den = t * num + den, num
    return num, den


def sqrt_quotients(d, count):
    root = isqrt(d)
    m, den, a = 0, 1, root
    out = [a]
    while len(out) < count:
        m = den * a - m
        den = (d - m * m) // den
        a = (root + m) // den
        out.append(a)
    return out


def least_solution(d, sign):
    """First convergent of the square root of d with norm `sign`, or None."""
    for count in range(1, 80):
        x, y = convergent(sqrt_quotients(d, count))
        if x * x - d * y * y == sign:
            return x, y
    return None


def legendre_by_squares(a, p):
    if a % p == 0:
        return 0
    return 1 if a % p in {x * x % p for x in range(1, p)} else -1


def count_below_diagonal(p, q):
    """Lattice points (k, j) with 1 <= k <= (p-1)/2, j >= 1 and j p < k q."""
    return sum(1 for k in range(1, (p + 1) // 2) for j in range(1, (q + 1) // 2) if j * p < k * q)


def search_form(p, middle):
    for a in range(0, isqrt(p) + 1):
        for b in range(1, isqrt(p) + 1):
            if a * a + middle * a * b + b * b == p:
                return a, b
    raise RuntimeError("no representation of " + str(p))


def accepted():
    rows = []
    lists = {
        "355/113": [3, 7, 15, 1], "integer": [5], "negative": [-2, 3, 4],
        "golden": [1] * 20, "e": [2, 1, 2, 1, 1, 4, 1, 1, 6, 1, 1, 8],
        "sqrt2": sqrt_quotients(2, 12), "sqrt61": sqrt_quotients(61, 11),
        "sqrt61 two periods": sqrt_quotients(61, 22), "small": [0, 1, 2],
    }
    for name, quotients in lists.items():
        p, q = convergent(quotients)
        rows.append(("cf " + name, "cf_convergent", [quotients, p, q, (-1) ** len(quotients)]))
    for d in SHOWCASE:
        x, y = least_solution(d, 1)
        rows.append(("pell+ " + str(d), "pell_positive", [d, x, y, 1, x, y]))
    u, v = least_solution(2, 1)
    x, y = u, v
    for _ in range(4):
        x, y = u * x + 2 * v * y, u * y + v * x
    rows.append(("pell+ 2 fifth power", "pell_positive", [2, u, v, 5, x, y]))
    for d in SHOWCASE:
        found = least_solution(d, -1)
        if found:
            rows.append(("pell- " + str(d), "pell_negative", [d, *found, 1, *found]))
    u, v = least_solution(13, -1)
    x, y = u, v
    for _ in range(2):
        x, y = u * x + 13 * v * y, u * y + v * x
    rows.append(("pell- 13 cube", "pell_negative", [13, u, v, 3, x, y]))
    for d in (4, 8, 20, 52, 100):
        rows.append(("no pell- " + str(d), "neg_pell_obstruction", [d, 0, d // 4, 0]))
    for d, q in ((3, 3), (6, 3), (7, 7), (21, 7), (46, 23), (1955, 23), (2134, 11)):
        rows.append(("no pell- %d via %d" % (d, q), "neg_pell_obstruction", [d, 1, q, isqrt(q)]))
    for p, q in ((3, 5), (3, 7), (5, 7), (5, 11), (7, 11), (13, 17), (19, 23), (61, 53), (101, 103),
                 (199, 197)):
        rows.append(("reciprocity %d %d" % (p, q), "quadratic_reciprocity_witness",
                     [p, isqrt(p), q, isqrt(q), legendre_by_squares(p, q),
                      legendre_by_squares(q, p), count_below_diagonal(p, q),
                      count_below_diagonal(q, p)]))
    for p in (2, 5, 13, 17, 29, 61, 1009, 10009):
        rows.append(("gauss " + str(p), "gaussian_split", [p, isqrt(p), *search_form(p, 0)]))
    for p in (3, 7, 13, 19, 31, 61, 1009, 10009):
        rows.append(("eisenstein " + str(p), "eisenstein_split", [p, isqrt(p), *search_form(p, 1)]))
    for n in (3, 7, 1003):
        rows.append(("two squares " + str(n), "sum_of_squares_obstruction", [n, 2, n // 4, 0]))
    for a, b in ((0, 0), (0, 1), (1, 0), (2, 3), (10, 5)):
        rows.append(("three squares %d %d" % (a, b), "sum_of_squares_obstruction",
                     [4 ** a * (8 * b + 7), 3, a, b]))
    return [(name, kind, fields, None) for name, kind, fields in rows]


def refused():
    """Entries with the fault stated by hand."""
    big = [61, 1766319049, 226153980, 1, 1766319049, 226153980]
    cf = "cf_convergent"
    pos = "pell_positive"
    neg = "pell_negative"
    obs = "neg_pell_obstruction"
    rec = "quadratic_reciprocity_witness"
    gau = "gaussian_split"
    eis = "eisenstein_split"
    squ = "sum_of_squares_obstruction"
    return [
        ("cf empty", cf, [[], 1, 0, 1], "cfLength"),
        ("cf too long", cf, [[1] * 65, 1, 1, -1], "cfLength"),
        ("cf zero quotient", cf, [[3, 0, 15], 3, 1, -1], "cfQuotient"),
        ("cf negative quotient", cf, [[3, 7, -1], 1, 1, -1], "cfQuotient"),
        ("cf wrong numerator", cf, [[3, 7, 15, 1], 356, 113, 1], "cfNumerator"),
        ("cf wrong denominator", cf, [[3, 7, 15, 1], 355, 114, 1], "cfDenominator"),
        ("cf wrong sign", cf, [[3, 7, 15, 1], 355, 113, -1], "cfSign"),
        ("pell+ d=1", pos, [1, 2, 1, 1, 2, 1], "pellDiscriminant"),
        ("pell+ negative d", pos, [-61, 1, 0, 1, 1, 0], "pellDiscriminant"),
        ("pell+ trivial base", pos, [61, 1, 0, 1, 1, 0], "pellBase"),
        ("pell+ last digit", pos, [61, 1766319049, 226153981, 1, 1766319049, 226153981], "pellBase"),
        ("pell+ square d", pos, [9, 3, 1, 1, 3, 1], "pellBase"),
        ("pell+ zero exponent", pos, [2, 3, 2, 0, 1, 0], "pellExponent"),
        ("pell+ large exponent", pos, [2, 3, 2, 65, 1, 0], "pellExponent"),
        ("pell+ wrong power", pos, [2, 3, 2, 2, 17, 13], "pellPower"),
        ("pell+ sign of y", pos, [2, 3, 2, 1, 3, -2], "pellPower"),
        ("pell- d=1", neg, [1, 0, 1, 1, 0, 1], "pellDiscriminant"),
        ("pell- positive base", neg, big, "pellBase"),
        ("pell- even exponent", neg, [2, 1, 1, 2, 3, 2], "pellParity"),
        ("pell- wrong power", neg, [2, 1, 1, 3, 7, 6], "pellPower"),
        ("obstruction mode", obs, [12, 2, 3, 0], "badMode"),
        ("obstruction wrong factor", obs, [14, 0, 3, 0], "obstructionFactor"),
        ("obstruction extra bound", obs, [12, 0, 3, 1], "unusedField"),
        ("obstruction prime 1 mod 4", obs, [34, 1, 17, 4], "obstructionResidue"),
        ("obstruction prime does not divide", obs, [34, 1, 7, 2], "obstructionDivisor"),
        ("obstruction composite 15", obs, [30, 1, 15, 3], "notPrime"),
        ("obstruction composite 39 with a full bound", obs, [78, 1, 39, 6], "notPrime"),
        ("obstruction short bound", obs, [78, 1, 39, 2], "trialBound"),
        ("obstruction witness one", obs, [7, 1, 1, 0], "notPrime"),
        ("reciprocity large", rec, [2003, 44, 3, 1, 1, 1, 0, 0], "primeTooLarge"),
        ("reciprocity composite", rec, [15, 3, 7, 2, 1, 1, 0, 0], "notPrime"),
        ("reciprocity bound", rec, [13, 2, 7, 2, 1, 1, 0, 0], "trialBound"),
        ("reciprocity even prime", rec, [2, 1, 7, 2, 1, 1, 3, 0], "evenPrime"),
        ("reciprocity equal primes", rec, [7, 2, 7, 2, 0, 0, 3, 3], "equalPrimes"),
        ("reciprocity first sum", rec, [3, 1, 5, 2, -1, -1, 2, 1], "latticeSumFirst"),
        ("reciprocity second sum", rec, [3, 1, 5, 2, -1, -1, 1, 0], "latticeSumSecond"),
        ("reciprocity first symbol", rec, [3, 1, 5, 2, 1, -1, 1, 1], "symbolFirst"),
        ("reciprocity second symbol", rec, [3, 1, 5, 2, -1, 1, 1, 1], "symbolSecond"),
        ("gauss wrong norm", gau, [13, 3, 2, 4], "splitNorm"),
        ("gauss inert prime", gau, [7, 2, 2, 1], "splitNorm"),
        ("gauss composite", gau, [25, 5, 3, 4], "notPrime"),
        ("eisenstein wrong norm", eis, [7, 2, 2, 2], "splitNorm"),
        ("eisenstein sign", eis, [7, 2, 1, -2], "splitNorm"),
        ("eisenstein composite", eis, [49, 7, 3, 5], "notPrime"),
        ("two squares residue", squ, [5, 2, 1, 0], "obstructionResidue"),
        ("two squares extra field", squ, [7, 2, 1, 1], "unusedField"),
        ("squares mode", squ, [7, 4, 1, 0], "badMode"),
        ("three squares exponent", squ, [7, 3, -1, 0], "formExponent"),
        ("three squares value", squ, [6, 3, 0, 0], "formValue"),
        ("malformed kind", "pell_cubic", [2, 3, 2], "unknownKind"),
        ("malformed empty kind", "", [], "unknownKind"),
        ("malformed short", gau, [13, 3, 2], "fieldCount"),
        ("malformed long", gau, [13, 3, 2, 3, 0], "fieldCount"),
        ("malformed empty", rec, [], "fieldCount"),
        ("malformed text", gau, ["13", 3, 2, 3], "fieldType"),
        ("malformed null", eis, [7, None, 1, 2], "fieldType"),
        ("malformed boolean", squ, [7, 2, True, 0], "fieldType"),
        ("malformed scalar quotients", cf, [3, 3, 1, -1], "fieldType"),
        ("malformed list for integer", pos, [[2], 3, 2, 1, 3, 2], "fieldType"),
        ("malformed nested quotients", cf, [[3, [7]], 22, 7, 1], "fieldType"),
    ]


def main():
    entries = [
        {"id": index, "name": name, "kind": kind, "fields": fields,
         "expected": fault if fault else "accepted"}
        for index, (name, kind, fields, fault) in enumerate(accepted() + refused(), start=1)
    ]
    lines = ",\n".join("  " + json.dumps(entry) for entry in entries)
    TARGET.write_text("[\n" + lines + "\n]\n", encoding="utf-8")
    good = sum(1 for entry in entries if entry["expected"] == "accepted")
    print("certificates:", len(entries), "accepted:", good, "refused:", len(entries) - good)


if __name__ == "__main__":
    main()
