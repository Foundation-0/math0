"""Independent, integer-only checks for the five certificate tables."""

import hashlib
import json
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from itertools import pairwise
from math import comb, gcd, isqrt
from pathlib import Path

DATA = Path(__file__).resolve().parent / "data"
TABLES = ("farey", "ieee", "rationals", "roots", "tree")
SCAN_LIMIT = 16_384


class Invalid(ValueError):
    """A certificate failed an explicit obligation."""


def require(ok, reason):
    if not ok:
        raise Invalid(reason)


def fields(row, keys):
    require(row.keys() == set(keys.split()), "record fields")


def integer_data(item):
    if type(item) is list:
        return all(map(integer_data, item))
    return type(item) is int


def decode(line):
    row = json.loads(line)
    require(type(row) is dict, "record type")
    canonical = json.dumps(row, separators=(",", ":"), sort_keys=True) + "\n"
    require(line == canonical.encode("ascii"), "noncanonical or duplicate keys")
    for key, item in row.items():
        if key == "path":
            require(type(item) is str, "tree path type")
        elif key != "negative" or item is not None:
            require(integer_data(item), "non-integer data")
    return row


def read_tables():
    names = {name + ".jsonl" for name in TABLES} | {"SHA256SUMS"}
    require({p.name for p in DATA.iterdir()} == names, "data file set")
    raw = {name: (DATA / (name + ".jsonl")).read_bytes() for name in TABLES}
    manifest = "".join(f"{hashlib.sha256(blob).hexdigest()}  {name}.jsonl\n"
                       for name, blob in raw.items())
    require((DATA / "SHA256SUMS").read_bytes() == manifest.encode("ascii"), "manifest")
    return {name: [decode(line) for line in blob.splitlines(keepends=True)]
            for name, blob in raw.items()}


def product(A, B):
    a, b, c, d = A
    x, y, z, w = B
    return [a*x + b*z, a*y + b*w, c*x + d*z, c*y + d*w]


def continuants(terms):
    """Multiply as matrices. Cross-check both columns against scalar recurrences."""
    require(terms and all(a > 0 for a in terms[1:]), "simple continued fraction")
    M = [1, 0, 0, 1]
    last, older = (1, 0), (0, 1)
    for n, a in enumerate(terms):
        M = product(M, [a, 1, 1, 0])
        p, u, q, v = M
        require((u, v) == last and (p, q) == (a*u + older[0], a*v + older[1]),
                "continuant columns")
        require(q > 0 and p*v - u*q == (-1 if n % 2 == 0 else 1), "determinant")
        older, last = last, (p, q)
        yield M


def finite(terms):
    """Evaluate from the bottom without a Euclidean expansion."""
    require(terms and (len(terms) == 1 or terms[-1] > 1), "canonical last term")
    value = Fraction(terms[-1])
    for a in reversed(terms[:-1]):
        require(value > 0, "nonpositive tail")
        value = a + 1 / value
    return value


def fibonacci_pair(n):
    if n == 0:
        return 0, 1
    a, b = fibonacci_pair(n // 2)
    c, d = a*(2*b - a), a*a + b*b
    return (d, c + d) if n % 2 else (c, d)


def rational_domain():
    for q in range(1, 41):
        for p in range(-2*q, 2*q + 1):
            if Fraction(p, q).denominator == q:
                yield p, q
    f, g = fibonacci_pair(500)
    yield g, f
    for sign in (1, -1):
        yield Fraction(sign*(10**100 + 1), 10**80 + 7).as_integer_ratio()


def rational(row, expected):
    fields(row, "P Q terms matrix")
    p, q, terms = row["P"], row["Q"], row["terms"]
    require((p, q) == expected, "rational domain")
    require(finite(terms) == Fraction(p, q), "rational value")
    M = list(continuants(terms))[-1]
    require(M == row["matrix"] and (M[0], M[2]) == (p, q), "rational matrix")
    # The other finite spelling, including [a0 - 1; 1] for integers.
    alternate = terms[:-1] + [terms[-1] - 1, 1]
    require(list(continuants(alternate))[-1][::2] == [p, q], "alternate expansion")


def sign(A, B, D):
    """Sign of A+B sqrt(D) by squaring only after separating signs."""
    if B < 0:
        return -sign(-A, -B, D)
    if B == 0:
        return (A > 0) - (A < 0)
    return 1 if A >= 0 or D*B*B > A*A else -1  # D is nonsquare


def compare_error(a, b, p, q, D):
    """Compare squared second-kind errors, including the equality case."""
    delta = sign(a*a - p*p + D*(b*b - q*q), 2*(p*q - a*b), D)
    require(delta > 0 or (delta == 0 and a == p and b == q), "better competitor")


def best(D, p, q, r, s, counts):
    """Exhaust 0 < b < s by determinant classes. Also scan small bounds literally."""
    require(0 < q <= s and abs(p*s - q*r) == 1, "adjacent basis")
    require((p*p - D*q*q)*(r*r - D*s*s) < 0, "bracket")
    # s |q sqrt(D) - p| < 1, without taking a square root.
    require(sign(1 - s*s*(p*p + D*q*q), 2*s*s*p*q, D) > 0, "Dirichlet")
    # A tie or improvement forces |a q - b p| < (q+b)/s < 2.
    # (a,b) = i(p,q) + j(r,s), so only three j remain. On each interval
    # the two error terms reinforce and |i| is smallest at one endpoint.
    for j in (-1, 0, 1):
        lo = (-j*s) // q + 1
        hi = (s - 1 - j*s) // q
        if lo > hi:
            continue
        require(lo >= 1 if j <= 0 else hi <= -1, "coefficient interval")
        i = lo if j <= 0 else hi
        a, b = i*p + j*r, i*q + j*s
        require(1 <= b < s and abs(a*q - b*p) == abs(j), "interval endpoint")
        compare_error(a, b, p, q, D)
    counts["bounds"] += 1
    counts["denominators"] += s - 1
    if s <= SCAN_LIMIT:
        for b in range(1, s):
            t = D*b*b
            a = isqrt(t)
            if 4*t > (2*a + 1)**2:
                a += 1
            compare_error(a, b, p, q, D)
        counts["scanned"] += s - 1
        counts["scan_bounds"] += 1


def cycle(row, D):
    a0, states, period = row["a0"], row["states"], row["period"]
    require(a0 == isqrt(D) and a0*a0 < D, "integer part")
    require(period and period[-1] == 2*a0 and period[:-1] == period[-2::-1],
            "palindrome or final quotient")
    require([a for m, d, a in states] == period, "period and states")
    require(len({(m, d) for m, d, a in states}) == len(states), "repeated state")
    m, d, a = 0, 1, a0
    for k, (u, v, h) in enumerate(states + states[:1], 1):
        require(m + u == a*d and d*v + u*u == D, "complete quotient transition")
        require(0 < u <= a0 and v > 0 and h > 0, "complete quotient domain")
        require(sign(u - h*v, 1, D) > 0 and sign(u - (h+1)*v, 1, D) < 0,
                "complete quotient floor")
        require((v == 1) == (k % len(period) == 0), "unit denominator phase")
        m, d, a = u, v, h
    require(states[-1][:2] == [a0, 1], "cycle boundary")


def unit_powers(D, positive, powers):
    x, y = positive
    require(len(powers) == 8, "power count")
    for k, (u, v) in enumerate(powers, 1):
        # Binomial expansion split by parity, independent of unit multiplication.
        parts = [0, 0]
        for j in range(k + 1):
            parts[j % 2] += comb(k, j) * x**(k-j) * y**j * D**(j//2)
        require(parts == [u, v] and u*u - D*v*v == 1, "power or norm")
        require(product([u, D*v, v, u], [u, -D*v, -v, u]) == [1, 0, 0, 1],
                "unit inverse")


SPECIAL = {
    61: (11, [29718, 3805], [1766319049, 226153980]),
    109: (15, [8890182, 851525], [158070671986249, 15140424455100]),
}


def root(row, D, counts):
    fields(row, "D a0 states period convergents negative positive powers")
    require(row["D"] == D, "radicand")
    cycle(row, D)
    length = len(row["period"])
    terms = [row["a0"]] + row["period"]*2 + row["period"][:1]
    matrices = list(continuants(terms))
    pairs = row["convergents"]
    require(pairs == [M[::2] for M in matrices[:-1]], "root convergents")
    hits, first = [], {}
    for n, (p, q) in enumerate(pairs):
        _, u, _, v = matrices[n]
        m, d, _ = row["states"][n % length]
        require(p == m*q + d*v and D*q == m*p + d*u, "tail identities")
        norm = p*p - D*q*q
        require(norm == (1 if n % 2 else -1)*d and norm*norm < 4*D, "signed norm gap")
        first.setdefault(norm, [p, q])
        r, s = matrices[n+1][::2]
        best(D, p, q, r, s, counts)
        # q^2 (q sqrt(D) - p)^2 = A - B sqrt(D).
        A, B = q*q*(p*p + D*q*q), 2*p*q**3
        legendre = sign(1 - 4*A, 4*B, D) > 0
        require(abs(norm) != 1 or legendre, "Pell approximation threshold")
        counts["legendre"] += legendre
        hits.append(sign(1 - 5*A, 5*B, D) > 0)
    require(all(any(hits[i:i+3]) for i in range(len(hits)-2)), "Hurwitz triples")
    require(row["positive"] == first.get(1) == pairs[length*(1 + length % 2)-1],
            "first positive unit")
    require(row["negative"] == first.get(-1) == (pairs[length-1] if length % 2 else None),
            "negative unit and parity")
    if D in SPECIAL:
        require((length, row["negative"], row["positive"]) == SPECIAL[D], "Pell anchor")
    unit_powers(D, row["positive"], row["powers"])
    counts.update(states=length, odd=length % 2, powers=len(row["powers"]),
                  hits=sum(hits), triples=len(hits)-2)


def interval(left, right, middle):
    a, b = left
    c, d = right
    u, v = middle
    require(b > 0 and d >= 0 and b*c - a*d == 1, "neighbor determinant")
    require(u == a+c and v == b+d and gcd(u, v) == 1, "reduced mediant")
    require(a*v < u*b and u*d < c*v, "strict mediant order")


def farey(row, N):
    fields(row, "N fractions")
    seq = row["fractions"]
    require(row["N"] == N and seq[0] == [0, 1] and seq[-1] == [1, 1], "Farey ends")
    # Inclusion by denominator, with phi(1) = 1.
    phi = [sum(gcd(a, b) == 1 for a in range(1, b+1)) for b in range(1, N+1)]
    require(len(seq) == 1 + sum(phi), "totient sum")
    for (a, b), (c, d) in pairwise(seq):
        require(1 <= b <= N and 1 <= d <= N and b+d > N, "Farey denominators")
        interval((a, b), (c, d), (a+c, b+d))


def insertion(previous, current, N):
    """Recover the entire new order by inserting the mediants due at N."""
    expanded = [previous[0]]
    for (a, b), (c, d) in pairwise(previous):
        if b + d == N:
            expanded.append([a+c, b+d])
        expanded.append([c, d])
    require(expanded == current, "Farey insertion")


def path_image(path, a, b):
    """Apply the path's fractional linear map to a/b, including infinity."""
    for step in reversed(path):
        if step == "L":
            b += a
        else:
            a += b
    return [a, b]


def node(row, index):
    fields(row, "path left right value")
    path = bin(index)[3:].replace("0", "L").replace("1", "R")
    require(row["path"] == path, "tree index")
    left, right, value = row["left"], row["right"], row["value"]
    require(left == path_image(path, 0, 1) and right == path_image(path, 1, 0),
            "tree endpoints")
    require(value == path_image(path, 1, 1), "tree image")
    interval(left, right, value)


def rounded_root(D, precision):
    shift = precision - isqrt(D).bit_length()
    z = D << (2*shift)
    h = isqrt(z)
    # Irrational input precludes a tie.
    return Fraction(h + (4*z > (2*h+1)**2), 1 << shift)


def rounded_reciprocal(remainder, precision):
    a, b = remainder.denominator, remainder.numerator
    shift = precision - (a // b).bit_length()
    # The positive complete quotients here are normal and at least one.
    a <<= max(0, shift)
    b <<= max(0, -shift)
    q, r = divmod(a, b)
    if 2*r > b or (2*r == b and q % 2):
        q += 1
    return Fraction(q << max(0, -shift), 1 << max(0, shift))


def ieee(row, key, roots):
    fields(row, "D bits ratio rational_terms rational_first iterated_terms iterated_first")
    D, bits = key
    require((row["D"], row["bits"]) == key, "witness identity")
    precision = {32: 24, 64: 53}[bits]
    x = rounded_root(D, precision)
    require(row["ratio"] == [x.numerator, x.denominator], "rounded square root")
    require(finite(row["rational_terms"]) == x, "dyadic expansion")
    length = len(roots[D]["period"])
    exact = [roots[D]["a0"]] + 2*roots[D]["period"]
    steps = []
    for _ in range(2*length):
        a = x // 1
        steps.append(a)
        residual = x - a  # Exact subtraction of the integral part of a dyadic.
        if not residual:
            break
        x = rounded_reciprocal(residual, precision)
    require(steps == row["iterated_terms"], "rounded reciprocal trace")
    for mode in ("rational", "iterated"):
        terms, n = row[mode + "_terms"], row[mode + "_first"]
        require(0 <= n < min(len(terms), 2*length - 1), "divergence index")
        require(terms[:n] == exact[:n] and terms[n] != exact[n], "first mismatch")
        require((n > length) == (bits == 64), "first period survival")
        prefixes = [M[::2] for M in continuants(terms)]
        require(all(p*p - D*q*q != 1 for p, q in prefixes), "positive Pell obstruction")
        require((roots[D]["negative"] in prefixes) == (bits == 64), "negative Pell prefix")


def reject(check, *args):
    try:
        check(*args)
    except Invalid:
        return
    raise Invalid(f"undetected mutation in {check.__name__}")


def mutations(tables, roots):
    """Change evidence after decoding, bypassing both hash and byte checks."""
    tested = 0

    def change(check, row, context, *changes):
        nonlocal tested
        for path, value in changes:
            altered = deepcopy(row)
            target = altered
            for part in path[:-1]:
                target = target[part]
            require(target[path[-1]] != value, "ineffective mutation")
            target[path[-1]] = value
            reject(check, altered, *context)
            tested += 1

    r = tables["rationals"][-3]
    change(rational, r, ((r["P"], r["Q"]),),
           (("P",), 0), (("Q",), 1), (("terms", 1), 0),
           (("terms",), r["terms"][:-1] + [1, 1]),
           *[(("matrix", j), -1) for j in range(4)])
    row = roots[61]
    change(root, row, (61, Counter()),
           (("D",), 62), (("a0",), 8), (("period", 1), 7), (("period", -1), 13),
           (("states", 1, 0), 0), (("states", 2, 1), 0), (("states", -1, 2), 1),
           (("convergents", 2, 0), 1), (("convergents", -1, 1), 1),
           (("positive",), row["powers"][1]), (("negative",), None),
           (("powers", 2), row["powers"][3]), (("powers", 7, 1), 1),
           (("powers",), row["powers"][:-1]))
    change(root, roots[3], (3, Counter()), (("negative",), [1, 1]))
    doubled = dict(row, states=row["states"]*2, period=row["period"]*2)
    reject(cycle, doubled, 61)
    tested += 1
    seq = tables["farey"][-1]
    change(farey, seq, (64,), (("N",), 63), (("fractions",), seq["fractions"][:-2]+[[1, 1]]),
           (("fractions", 0, 1), 2), (("fractions", 10), seq["fractions"][11]))
    change(node, tables["tree"][5], (6,), (("path",), "LL"),
           (("left", 0), 7), (("right", 1), 22), (("value", 0), 77))
    for row in tables["ieee"]:
        change(ieee, row, ((row["D"], row["bits"]), roots),
               (("bits",), 16), (("ratio", 0), 0),
               (("rational_terms", 1), 9), (("iterated_terms", -1), -1),
               (("rational_first",), 0), (("iterated_first",), 0))
    for bad in (b'{"a":1,"a":1}\n', b'{"a":true}\n', b'{"a":1.0}\n'):
        reject(decode, bad)
        tested += 1
    # Deliberately reverse a true error comparison and break both interval laws.
    reject(compare_error, 3, 2, 1, 1, 2)
    reject(best, 2, 1, 1, 4, 3, Counter())
    reject(insertion, [[0, 1], [1, 1]], [[0, 1], [1, 1]], 2)
    reject(interval, (0, 1), (2, 3), (2, 4))
    reject(interval, (0, 1), (1, 2), (1, 2))
    return tested + 5


def main():
    t = read_tables()
    counts = Counter()
    for row, pair in zip(t["rationals"], rational_domain(), strict=True):
        rational(row, pair)
    Ds = [D for D in range(2, 121) if isqrt(D)**2 != D]
    roots = {}
    for row, D in zip(t["roots"], Ds, strict=True):
        root(row, D, counts)
        roots[D] = row
    for row, N in zip(t["farey"], range(1, 65), strict=True):
        farey(row, N)
        if N > 1:
            insertion(t["farey"][N-2]["fractions"], row["fractions"], N)
    for row, i in zip(t["tree"], range(1, 1024), strict=True):
        node(row, i)
    require(len({tuple(r["value"]) for r in t["tree"]}) == 1023, "tree duplicates")
    keys = [(D, bits) for D in (61, 109) for bits in (32, 64)]
    for row, key in zip(t["ieee"], keys, strict=True):
        ieee(row, key, roots)
        print(f"sqrt({key[0]}) binary{key[1]} first differences "
              f"dyadic={row['rational_first']} iterated={row['iterated_first']}")
    caught = mutations(t, roots)
    print(f"PASS records={sum(map(len, t.values()))} rationals={len(t['rationals'])} "
          f"roots={len(roots)} states={counts['states']} odd={counts['odd']} "
          f"powers={counts['powers']} convergents={counts['bounds']}")
    print(f"best bounds={counts['bounds']} denominators={counts['denominators']} "
          f"direct_bounds={counts['scan_bounds']} direct_b={counts['scanned']} "
          f"Legendre_hits={counts['legendre']} Hurwitz_hits={counts['hits']} "
          f"triples={counts['triples']}")
    print(f"Farey orders={len(t['farey'])} neighbors="
          f"{sum(len(s['fractions'])-1 for s in t['farey'])} tree={len(t['tree'])} "
          f"IEEE={len(t['ieee'])} mutations_rejected={caught}")


if __name__ == "__main__":
    main()
