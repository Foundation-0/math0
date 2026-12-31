"""Extract the diagonal coefficients from independent finite-field quadratures."""

from hashlib import sha256
import json
from math import factorial, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
Q = 31
PRIMES = (
    9772811191393976321,
    14240382021745508353,
    14379993610193993729,
    14659216787090964481,
    10261451750963675137,
    13751741462175809537,
)
WITNESSES = (3, 5, 3, 11, 5, 3)
SCALES = range(1, 5)


def check(ok, why):
    if not ok:
        raise ValueError(why)


def prove_primes():
    check(len(set(PRIMES)) == 6, "prime collision")
    for p, a in zip(PRIMES, WITNESSES, strict=True):
        # For any prime divisor r of p, ord_r(a) contains the 2-part of p-1.
        # Thus r > sqrt(p), forcing primality.
        check(2**63 < p < 2**64 and (p - 1) % (1 << 32) == 0, "invalid Proth form")
        check(pow(a, (p - 1) // 2, p) == p - 1, "compositeness")
        z = pow(2, (p - 1) // Q, p)
        check(z != 1 and pow(z, Q, p) == 1, "bad root")
        check(len({pow(c, Q, p) for c in SCALES}) == 4, "aliased scales")
    for triple in (PRIMES[:3], PRIMES[3:]):
        check(prod(triple) > 3**110, "CRT field product too small")


def parse_bins(data, primes=PRIMES, nmax=11):
    bins = {}
    for line in data.splitlines():
        p, c, n, *v = map(int, line.split())
        check((p, c, n) not in bins, "repeated grid")
        check(len(v) == Q and all(0 <= x < p for x in v), "invalid grid")
        bins[p, c, n] = v
    check(
        set(bins)
        == {(p, c, n) for p in primes for c in SCALES for n in range(1, nmax + 1)},
        "incomplete grid transcript",
    )
    return bins


def interpolate(vals, p):
    """Coefficients of a cubic by Lagrange interpolation on c**31."""
    out = [0] * 4
    xx = [pow(c, Q, p) for c in SCALES]
    for x, y in zip(xx, vals, strict=True):
        b, den = [1], 1
        for z in xx:
            if x != z:
                b = [(u - z * v) % p for u, v in zip([0] + b, b + [0], strict=True)]
                den = den * (x - z) % p
        for j in range(4):
            out[j] = (out[j] + b[j] * y * pow(den, -1, p)) % p
    return out


def diagonal(bins, p, n):
    root = pow(2, (p - 1) // Q, p)
    normal = factorial(n) * pow(Q, -n, p) % p
    answers = {}
    for s in range(2 * n - 2, 3 * n - 2):
        weights = [pow(root, -s * i, p) for i in range(Q)]
        vals = []
        for c in SCALES:
            t = sum(x * w for x, w in zip(bins[p, c, n], weights, strict=True))
            vals.append(t * normal * pow(c, -s * n, p) % p)
        poly = interpolate(vals, p)
        d = (3 * n * (n - 1) - s * n) // Q
        check(d <= 3 and not any(poly[d + 1 :]), "impossible alias degree")
        answers[s] = poly[0]
    return answers


def crt(residues, primes):
    modulus = prod(primes)
    return (
        sum(residues[p] * (modulus // p) * pow(modulus // p, -1, p) for p in primes)
        % modulus
    )


def parse_counts(data, nmax):
    values = {}
    for line in data.splitlines():
        n, s, v = map(int, line.split())
        check((n, s) not in values and 0 <= v <= 3 ** (n * (n - 1)), "bad score row")
        values[n, s] = v
    check(
        set(values)
        == {(n, s) for n in range(1, nmax + 1) for s in range(2 * n - 2, 3 * n - 2)},
        "incomplete score histogram",
    )
    return values


def literal(n):
    """No pruning, memoization, or symmetry. Visit all assignments through n=4."""
    from itertools import permutations

    counts = dict.fromkeys(range(2 * n - 2, 3 * n - 2), 0)
    fixtures = list(permutations(range(n), 2))
    scores = [0] * n

    def visit(k):
        if k == len(fixtures):
            if max(scores) == min(scores):
                counts[scores[0]] += 1
            return
        i, j = fixtures[k]
        for x, y in [(3, 0), (1, 1), (0, 3)]:
            scores[i] += x
            scores[j] += y
            visit(k + 1)
            scores[i] -= x
            scores[j] -= y

    visit(0)
    return counts


def bfile(name):
    path = HERE.parent / "sources" / name
    return dict(
        tuple(map(int, line.split()))
        for line in path.read_text().splitlines()
        if line and not line.startswith("#")
    )


def oeis():
    folder = HERE.parent / "sources"
    data = (folder / "oeis.json").read_bytes()
    check(
        sha256(data).hexdigest()
        == "5808134319c8a318adecab113aae01fbf351e7f1d1c87e23866e2d4e2bf4eff0",
        "unexpected sequence revision",
    )
    (record,) = json.loads(data)
    values = bfile("b380592.txt")
    check(
        record["number"] == 380592
        and record["offset"] == "1,2"
        and record["name"] in (folder / "A380592.html").read_text()
        and len(values) == 8
        and values == dict(enumerate(map(int, record["data"].split(",")), 1)),
        "OEIS snapshot mismatch",
    )
    return values


def check_integer_widths():
    # Per-team demand fixes the focal team's score in its remaining fixtures.
    # Every subtree count is bounded by the product of the largest row coefficients.
    poly, bound = [1], 1
    for k in range(1, 12):
        bound *= max(poly)
        width = 64 if k <= 7 else 128 if k <= 10 else 192
        check(bound + 1 < 1 << width, "insufficient width")
        for _ in range(2):
            poly = [
                sum(poly[i - j] for j in [0, 1, 3] if 0 <= i - j < len(poly))
                for i in range(len(poly) + 3)
            ]


def parity_counts(n):
    """Fixed points of leg swaps and independent XOR translations on binary blocks."""
    from itertools import combinations, product

    sizes = [1 << j for j in range(n.bit_length()) if (n >> j) & 1]
    pairs = list(combinations(range(len(sizes)), 2))
    counts = dict.fromkeys(range(2 * n - 2, 3 * n - 2), 0)
    for matches in product(((6, 0), (2, 2), (0, 6)), repeat=len(pairs)):
        score = [2 * (b - 1) for b in sizes]
        for (i, j), (x, y) in zip(pairs, matches, strict=True):
            score[i] += sizes[j] * x
            score[j] += sizes[i] * y
        if len(set(score)) == 1:
            counts[score[0]] += 1
    return counts


def summary(scores, bins):
    """Check both CRT reconstructions against every integer row, then invariants."""
    from math import comb

    prove_primes()
    check_integer_widths()
    published = oeis()
    published.update(
        {9: 6939097800033895442470737, 10: 121040215950296718995771508111153}
    )
    no_draw = bfile("b007080.txt")
    result = []
    for n in range(1, 12):
        vals = {p: diagonal(bins, p, n) for p in PRIMES}
        fixed = parity_counts(n)
        total = 0
        for s in range(2 * n - 2, 3 * n - 2):
            residues = {p: vals[p][s] for p in PRIMES}
            v = scores[n, s]
            check(
                v == crt(residues, PRIMES[:3]) == crt(residues, PRIMES[3:]),
                f"score differs between integer and CRT runs at {n} {s}",
            )
            check((v - fixed[s]) % 2 == 0, "2-group orbit congruence")
            if n in (2, 3, 5, 7, 11):
                k = s - 2 * (n - 1)
                check((v - comb(n - 1, k) * 2**k) % n == 0, "cyclic orbit congruence")
            total += v
        check(
            scores[n, 2 * n - 2] == 1 and scores[n, 3 * n - 3] == no_draw[n],
            "endpoint mismatch",
        )
        check(0 < total <= 3 ** (n * (n - 1)), "total out of bounds")
        if n in published:
            check(total == published[n], "published/reference total")
        result.append(
            dict(n=n, total=total, mod=[sum(vals[p].values()) % p for p in PRIMES])
        )
    return dict(primes=list(PRIMES), rows=result)


def verify(scores, bins, certificate, backtrack):
    expected = summary(scores, bins)
    check(
        json.dumps(certificate, sort_keys=True) == json.dumps(expected, sort_keys=True),
        "CRT total or residue mismatch",
    )
    check(
        {k: v for k, v in scores.items() if k[0] <= 8} == backtrack,
        "labelled backtrack mismatch",
    )
    for n in range(1, 5):
        for s, v in literal(n).items():
            check(scores[n, s] == v, "full enumeration mismatch")
    return expected


def artifacts():
    scores = parse_counts((HERE / "scores.txt").read_text(), 11)
    bins = parse_bins((HERE / "grids.txt").read_text())
    certificate = json.loads((HERE / "totals.json").read_text())
    backtrack = parse_counts((HERE / "backtrack.txt").read_text(), 8)
    return scores, bins, certificate, backtrack


if __name__ == "__main__":
    import sys

    if sys.argv[1:] == ["--emit"]:
        data = summary(
            parse_counts((HERE / "scores.txt").read_text(), 11),
            parse_bins((HERE / "grids.txt").read_text()),
        )
        print(json.dumps(data, indent=2))
    else:
        for row in verify(*artifacts())["rows"]:
            print(row["n"], row["total"])
