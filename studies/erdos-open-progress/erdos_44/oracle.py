"""Independent exact recomputation of all finite experiments and tamper checks."""
from functools import lru_cache
from itertools import combinations_with_replacement
import json
from math import gcd
from pathlib import Path
import sys


PREFIXES = ((1,), (1, 2), (1, 2, 4))
PRIMES = (3, 5, 7, 11)
FAMILIES = ("Singer", "Bose", "Ruzsa")
LIMIT = 40
SMALL_FIELDS = set("A M k X".split())
ORBIT_FIELDS = set("A family q M S n k X u c tmin tmax hmin hmax".split())


class Invalid(ValueError):
    """The supplied certificate fails a checked condition."""


def check(condition, detail):
    if not condition:
        raise Invalid(detail)


def unique_object(pairs):
    obj = dict(pairs)
    check(len(obj) == len(pairs), "duplicate JSON key")
    return obj


def no_reals(token):
    raise Invalid("noninteger JSON number")


def load_data(source):
    return json.loads(source, object_pairs_hook=unique_object,
                      parse_float=no_reals, parse_constant=no_reals)


def object_keys(obj, keys):
    check(type(obj) is dict and set(obj) == keys, "incorrect fields")


def integer_vector(obj):
    return type(obj) is list and all(type(v) is int for v in obj)


def witness(record, prefix, limit):
    check(integer_vector(record["A"]) and tuple(record["A"]) == prefix,
          "wrong prescribed set")
    check(type(record["M"]) is int and record["M"] == limit, "wrong endpoint")
    x = record["X"]
    check(integer_vector(x), "witness type")
    check(x == sorted(set(x)), "witness order or duplicate")
    check(x[:len(prefix)] == list(prefix), "prescribed initial segment")
    check(x[-1] <= limit, "witness exceeds endpoint")
    sums = {a + b for a, b in combinations_with_replacement(x, 2)}
    check(2 * len(sums) == len(x) * (len(x) + 1), "non-Sidon witness")
    check(type(record["k"]) is int and record["k"] == len(x), "witness size")


@lru_cache(maxsize=None)
def unrestricted(prefix):
    """Enumerate every increasing extension, testing new sums by bit shifts."""
    best = [0] * (LIMIT + 1)
    universe = (1 << (LIMIT + 1)) - 1

    def grow(marks, mask, occupied):
        top = marks[-1]
        best[top] = max(best[top], len(marks))
        options = universe ^ ((1 << (top + 1)) - 1)
        for y in marks:
            options &= ~(occupied >> y)
        while options:
            bit = options & -options
            options ^= bit
            z = bit.bit_length() - 1
            newmask = mask | bit
            grow(marks + (z,), newmask, occupied | (newmask << z))

    seed_mask = sum(1 << x for x in prefix)
    seed_sums = sum(1 << (x + y) for x, y in combinations_with_replacement(prefix, 2))
    grow(prefix, seed_mask, seed_sums)
    for i in range(1, len(best)):
        best[i] = max(best[i], best[i - 1])
    return tuple(best)


def small_check(record, prefix, m):
    object_keys(record, SMALL_FIELDS)
    witness(record, prefix, m)
    check(record["k"] == unrestricted(prefix)[m], "nonoptimal small witness")


def field_powers(p, relation):
    """Compute X^i independently by polynomial exponentiation modulo X^d - relation."""
    d = len(relation)
    check(all((pow(t, d, p) - sum(c * pow(t, j, p)
                    for j, c in enumerate(relation))) % p for t in range(p)),
          "reducible defining polynomial")

    def multiply(a, b):
        product = [0] * (2 * d - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                product[i + j] += x * y
        for k in range(2 * d - 2, d - 1, -1):
            for j, c in enumerate(relation):
                product[k - d + j] += c * product[k]
        return tuple(v % p for v in product[:d])

    for i in range(p ** d - 1):
        e = i
        result = (1,) + (0,) * (d - 1)
        factor = (0, 1) + (0,) * (d - 2)
        while e:
            if e & 1:
                result = multiply(result, factor)
            factor = multiply(factor, factor)
            e >>= 1
        yield result


@lru_cache(maxsize=None)
def template(family, p):
    j = PRIMES.index(p)
    if family == "Ruzsa":
        m = p * (p - 1)
        g = (2, 2, 3, 2)[j]
        powers = [pow(g, i, p) for i in range(p - 1)]
        check(set(powers) == set(range(1, p)), "Ruzsa generator")
        # x = i + (p-1)t with t = i-g^i modulo p by CRT.
        seed = sorted(i + (p - 1) * ((i - y) % p) for i, y in enumerate(powers))
    elif family == "Singer":
        m = p * p + p + 1
        vectors = list(field_powers(p, ((2, 2, 3, 2)[j], 0, 1)))
        projective = set()
        for v in vectors[:m]:
            pivot = next(x for x in v if x)
            projective.add(tuple((x * pow(pivot, -1, p)) % p for x in v))
        check(len(projective) == m, "Singer projective period")
        seed = [i for i in range(m) if vectors[i][2] == 0]
    else:
        m = p * p - 1
        relation = ((1, 1), (2, 2), (2, 2), (3, 1))[j]
        vectors = list(field_powers(p, relation))
        check(len(set(vectors)) == m, "Bose generator")
        seed = [i for i, v in enumerate(vectors) if v[1] == 1]
    check(len(seed) == p + {"Singer": 1, "Bose": 0, "Ruzsa": -1}[family],
          "seed size")
    residues = {(s + t) % m for s, t in combinations_with_replacement(seed, 2)}
    check(2 * len(residues) == len(seed) * (len(seed) + 1), "modular Sidon")
    return m, tuple(seed)


@lru_cache(maxsize=None)
def subset_tables(n):
    """Bit j of cover[i] is one iff subset j contains every element of i."""
    count = 1 << n
    by_size = [0] * (n + 1)
    columns = [0] * n
    for subset in range(count):
        flag = 1 << subset
        by_size[subset.bit_count()] |= flag
        for i in range(n):
            if (subset >> i) & 1:
                columns[i] |= flag
    cover = [(1 << count) - 1]
    for column in columns:
        cover += [column & table for table in cover]
    return tuple(cover), tuple(reversed(by_size))


def deleted(bad, by_deletions):
    for j, layer in enumerate(by_deletions):
        if layer & ~bad:
            return j
    raise Invalid("empty subset unexpectedly forbidden")


def evaluate(prefix, tail):
    """Compute all conflicts and both optima simultaneously, using full truth tables."""
    cover, layers = subset_tables(len(tail))
    anchor_sums = {x + y for x, y in combinations_with_replacement(prefix, 2)}
    mixed = {}
    bad_all = 0
    bad_triple = 0
    count = 0
    letters = [(y, 1 << i) for i, y in enumerate(tail)]
    for y, flag in letters:
        for a in prefix:
            s = y + a
            if s in anchor_sums:
                bad_all |= cover[flag]
            seen = mixed.setdefault(s, [])
            for bit in seen:
                bad_all |= cover[flag | bit]
            seen.append(flag)
    for (x, i), (y, j) in combinations_with_replacement(letters, 2):
        s = x + y
        if s in anchor_sums:
            bad_all |= cover[i | j]
        for bit in mixed.get(s, ()):
            bad_triple |= cover[i | j | bit]
            count += 1 if i == j else 2
    h = deleted(bad_triple, layers)
    total = len(prefix) + len(tail) - deleted(bad_all | bad_triple, layers)
    return total, count, h


@lru_cache(maxsize=None)
def orbit_stats(family, p, prefix):
    m, seed = template(family, p)
    sizes = []
    counts = []
    hits = []
    for u in range(1, m):
        if gcd(u, m) != 1:
            continue
        rotated = [u * x % m for x in seed]
        for c in range(m):
            lift = ((x + c) % m or m for x in rotated)
            tail = [x for x in lift if x > prefix[-1]]
            k, t, h = evaluate(prefix, tail)
            sizes.append(k)
            counts.append(t)
            hits.append(h)
    return dict(n=len(sizes), k=max(sizes), tmin=min(counts), tmax=max(counts),
                hmin=min(hits), hmax=max(hits))


def orbit_check(record, family, p, prefix):
    object_keys(record, ORBIT_FIELDS)
    check(record["family"] == family, "family")
    check(type(record["q"]) is int and record["q"] == p, "field size")
    m, seed = template(family, p)
    witness(record, prefix, m)
    check(integer_vector(record["S"]) and tuple(record["S"]) == seed, "seed")
    u, c = record["u"], record["c"]
    check(type(u) is int and 1 <= u < m and gcd(u, m) == 1, "unit multiplier")
    check(type(c) is int and 0 <= c < m, "shift")
    inverse = pow(u, -1, m)
    check(all(inverse * (x - c) % m in seed for x in record["X"][len(prefix):]),
          "witness outside lift")
    for name, target in orbit_stats(family, p, prefix).items():
        check(type(record[name]) is int and record[name] == target,
              "wrong orbit " + name)


def verify(data):
    object_keys(data, {"small", "affine"})
    small = data["small"]
    affine = data["affine"]
    starts = [(a, m) for a in PREFIXES for m in range(a[-1] + 1, LIMIT + 1)]
    orbits = [(f, p, a) for f in FAMILIES for p in PRIMES for a in PREFIXES]
    check(type(small) is list and len(small) == len(starts), "small length")
    check(type(affine) is list and len(affine) == len(orbits), "affine length")
    for record, key in zip(small, starts):
        small_check(record, *key)
    for record, key in zip(affine, orbits):
        orbit_check(record, *key)


def negative_controls(data):
    """Each corrupt input must fail at its expected validator, without uncaught errors."""
    passed = []

    def reject(name, reason, operation, argument):
        try:
            operation(argument)
        except Invalid as err:
            check(str(err) == reason, "wrong failure for " + name + ": " + str(err))
            passed.append(name)
            return
        raise Invalid("accepted corrupted input " + name)

    def corrupt(section, i, changes, reason, name):
        rows = data[section].copy()
        rows[i] = rows[i] | changes
        reject(name, reason, verify, data | {section: rows})

    reject("duplicate keys", "duplicate JSON key", load_data, '{"A":1,"A":2}')
    reject("nonintegral token", "noninteger JSON number", load_data, '{"M":1e-1}')
    reject("nonfinite token", "noninteger JSON number", load_data, '{"M":NaN}')
    reject("unrecognized top-level field", "incorrect fields", verify, data | {"extra": 1})
    for section in ("small", "affine"):
        rows = data[section]
        reject(section + " omission", section + " length", verify, data | {section: rows[1:]})
        reject(section + " duplication", section + " length", verify, data | {section: rows * 2})
        corrupt(section, 0, {"extra": 0}, "incorrect fields", section + " extra field")
        corrupt(section, 0, {"A": [True]}, "wrong prescribed set", section + " boolean anchor")
        corrupt(section, 0, {"M": rows[0]["M"] + 1}, "wrong endpoint", section + " endpoint")
        corrupt(section, 0, {"k": rows[0]["k"] + 1}, "witness size", section + " inflation")

    def small_bad(name, index, x, reason):
        corrupt("small", index, {"X": x, "k": len(x)}, reason, name)

    # The rows at indices 38 and 76 correspond to the first two prefixes at M = 40.
    small_bad("empty union", 38, [], "prescribed initial segment")
    small_bad("duplicate mark", 38, [1, 1], "witness order or duplicate")
    small_bad("unsorted marks", 38, [5, 1], "witness order or duplicate")
    small_bad("oversize mark", 38, [1, 41], "witness exceeds endpoint")
    small_bad("boolean mark", 38, [True, 4], "witness type")
    small_bad("short valid union", 38, [1, 5, 11], "nonoptimal small witness")
    small_bad("new-only collision", 38, [1, 4, 5, 6], "non-Sidon witness")
    small_bad("one-old diagonal", 38, [1, 2, 3], "non-Sidon witness")
    small_bad("one-old distinct", 38, [1, 2, 5, 6], "non-Sidon witness")
    small_bad("two-old mixed", 76, [1, 2, 5, 6], "non-Sidon witness")
    small_bad("three-old", 76, [1, 2, 3], "non-Sidon witness")
    small_bad("missing anchor", -1, [1, 2, 5], "prescribed initial segment")

    def affine_bad(name, changes, reason, i=0):
        corrupt("affine", i, changes, reason, name)

    affine_bad("wrong family", {"family": "Ruzsa"}, "family")
    affine_bad("wrong field", {"q": 5}, "field size")
    affine_bad("truncated seed", {"S": [0, 1]}, "seed")
    affine_bad("out-of-range multiplier", {"u": 14}, "unit multiplier")
    affine_bad("nonunit", {"u": 2}, "unit multiplier", 12)
    affine_bad("negative shift", {"c": -1}, "shift")
    affine_bad("unreduced shift", {"c": 13}, "shift")
    affine_bad("short affine union", {"X": [1], "k": 1}, "wrong orbit k")
    affine_bad("valid unrelated union", {"X": [1, 2, 4, 8], "k": 4, "u": 1, "c": 0},
               "witness outside lift")
    for field in ("n", "hmin", "hmax", "tmin", "tmax"):
        affine_bad("inflated " + field, {field: data["affine"][0][field] + 1},
                   "wrong orbit " + field)
    check(len(passed) == len(set(passed)) and len(passed) >= 25, "control total")
    return len(passed)


def main():
    if len(sys.argv) > 2:
        raise SystemExit("usage: python3 -I -B oracle.py [results.json]")
    path = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).with_name("results.json")
    data = load_data(path.read_text(encoding="utf-8"))
    verify(data)
    n = negative_controls(data)
    print("INDEPENDENT_ORACLE=PASS")
    print("SMALL_ROWS=" + str(len(data["small"])))
    print("AFFINE_ROWS=" + str(len(data["affine"])))
    print("AFFINE_PAIRS=" + str(sum(r["n"] for r in data["affine"])))
    print(f"NEGATIVE_CONTROLS={n}/{n}")


if __name__ == "__main__":
    main()
