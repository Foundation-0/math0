"""Standalone exact integer checker. All combinatorial data are rebuilt."""

import ast
import hashlib
import itertools
import json
import math
from fractions import Fraction


class Rejected(ValueError):
    pass


def check(ok, reason):
    if not ok:
        raise Rejected(reason)


def audit():
    with open(__file__, "rb") as f:
        tree = ast.parse(f.read())
    allowed = {"ast", "hashlib", "itertools", "json", "math", "fractions"}
    for x in ast.walk(tree):
        check(not isinstance(x, (ast.Assert, ast.Div)), "unsafe syntax")
        if isinstance(x, ast.Constant):
            check(type(x.value) not in (float, complex), "inexact constant")
        if isinstance(x, ast.Import):
            check(all(a.name in allowed for a in x.names), "foreign import")
        if isinstance(x, ast.ImportFrom):
            check(x.level == 0 and x.module in allowed, "foreign import")
        if isinstance(x, ast.Call) and isinstance(x.func, ast.Name):
            check(
                x.func.id
                not in ("float", "complex", "eval", "exec", "compile", "__import__", "pow"),
                "unsafe call",
            )
        if isinstance(x, ast.Pow):
            raise Rejected("power")
        # Attribute access can also leak floats (math.sqrt, math.pow, math.e,
        # int.__truediv__ ...); only exact integer helpers of math are allowed.
        if isinstance(x, ast.Attribute):
            check(
                not (isinstance(x.value, ast.Name) and x.value.id == "math")
                or x.attr in ("comb", "factorial", "gcd", "prod"),
                "inexact math attribute",
            )
            check(
                x.attr not in ("__truediv__", "__rtruediv__", "__float__", "__pow__", "__rpow__"),
                "unsafe attribute",
            )
    print("AST OK  floats=0 true_div=0 assert=0 imports=stdlib")


def unique(pairs):
    obj = {}
    for key, val in pairs:
        check(key not in obj, "duplicate key")
        obj[key] = val
    return obj


def invalid_number(_):
    raise Rejected("noninteger number")


def parse(raw):
    # Every malformed input is reported as a rejection, never as a crash.
    try:
        return json.loads(
            raw, object_pairs_hook=unique, parse_float=invalid_number, parse_constant=invalid_number
        )
    except Rejected:
        raise
    except (ValueError, RecursionError):
        raise Rejected("malformed JSON") from None


def keys(obj, names):
    check(type(obj) is dict and set(obj) == set(names.split()), "object keys")


def integer(x):
    check(type(x) is int, "integer required")
    return x


def array(x, size):
    check(type(x) is list and len(x) == size, "array size")
    return x


def rational(x):
    a, b = array(x, 2)
    check(integer(b) > 0 and math.gcd(integer(a), b) == 1, "fraction")
    return Fraction(a, b)


def edges(f, n):
    size = 3 if f == "3graph" else 2
    return sorted(itertools.combinations(range(n), size), key=lambda e: e[::-1])


def pattern(f, obj, n):
    keys(obj, "n edges")
    check(integer(obj["n"]) == n, "pattern size")
    es = edges(f, n)
    check(type(obj["edges"]) is list, "edge list")
    seen = set()
    mask = 0
    for raw in obj["edges"]:
        e = tuple(integer(i) for i in array(raw, 3 if f == "3graph" else 2))
        check(all(0 <= i < n for i in e), "vertex range")
        pair = tuple(sorted(e))
        check(pair in es and pair not in seen, "invalid edge")
        seen.add(pair)
        if e == pair:
            mask |= 1 << es.index(pair)
        else:
            check(f == "tournament", "edge order")
    if f == "tournament":
        check(len(seen) == len(es), "incomplete tournament")
    return mask


def induced(f, x, n, p):
    es = edges(f, n)
    out = 0
    for j, e in enumerate(edges(f, len(p))):
        a = tuple(p[k] for k in e)
        b = tuple(sorted(a))
        value = (x >> es.index(b)) & 1
        if f == "tournament" and a != b:
            value ^= 1
        out |= value << j
    return out


def orbit_function(f, n):
    # Split the incidence word into chunks. Each permutation acts by a
    # bit permutation followed by fixed orientation flips in tournaments.
    es = edges(f, n)
    perms = list(itertools.permutations(range(n)))
    moves = [[] for e in es]
    flips = []
    for p in perms:
        flip = 0
        for i, e in enumerate(es):
            a = tuple(p[j] for j in e)
            b = tuple(sorted(a))
            moves[i].append(1 << es.index(b))
            if f == "tournament" and a != b:
                flip |= 1 << es.index(b)
        flips.append(flip)
    tables = []
    for start in range(0, len(es), 7):
        tab = [flips if not start else [0] * len(perms)]
        for col in moves[start : start + 7]:
            tab += [[u ^ v for u, v in zip(row, col)] for row in tab]
        tables.append(tab)

    def orbit(x):
        # Fold every 7-bit chunk; correct for any number of chunks.
        check(0 <= x < 1 << len(es), "word range")
        if not tables:
            return flips
        words = tables[0][x & 127]
        for i, tab in enumerate(tables[1:], 1):
            words = [a ^ b for a, b in zip(words, tab[(x >> (7 * i)) & 127])]
        return words

    return orbit


def admissible(f, x, n, forbidden):
    for m, banned in forbidden:
        for p in itertools.permutations(range(n), m):
            if induced(f, x, n, p) & banned == banned:
                return False
    return True


SPACES = {}


def space(f, n, forbidden=()):
    key = (f, n, forbidden)
    if key in SPACES:
        return SPACES[key]
    order = math.factorial(n)
    count = 1 << len(edges(f, n))
    allowed = (
        bytearray(admissible(f, i, n, forbidden) for i in range(count))
        if forbidden
        else bytearray([1]) * count
    )
    total = sum(allowed)
    relabel = orbit_function(f, n)
    models = {}
    covered = 0
    for x in range(count):
        if not allowed[x]:
            continue
        words = relabel(x)
        orbit = set(words)
        aut = words.count(x)
        check(min(orbit) == x and aut > 0 and len(orbit) * aut == order, "orbit")
        for y in orbit:
            check(allowed[y], "overlap or forbidden")
            allowed[y] = 0
        covered += order // aut
        models[x] = aut
    check(covered == total and not any(allowed), "incomplete space")
    SPACES[key] = models, total, relabel
    return SPACES[key]


def selftest():
    audit()
    for f, counts in [
        ("graph", (4, 11, 34, 156)),
        ("tournament", (2, 4, 12, 56, 456)),
        ("3graph", (2, 5, 34)),
    ]:
        for n, count in enumerate(counts, 3):
            reps, total, _ = space(f, n)
            check(len(reps) == count, "enumeration self-test")
            print("orbits", f, n, len(reps), "labeled", total)


def flag_index(f, n, forbidden, t, r):
    m = (n + t) // 2
    h = len(edges(f, t))
    library = {}
    for x in range(r, 1 << len(edges(f, m)), 1 << h):
        if x in library or not admissible(f, x, m, forbidden):
            continue
        group = {induced(f, x, m, tuple(range(t)) + p) for p in itertools.permutations(range(t, m))}
        check(min(group) == x, "flag orbit")
        for member in group:
            library[member] = x
    flags = sorted(set(library.values()))
    return len(flags), {k: flags.index(v) for k, v in library.items()}


PRODUCTS = {}


def products(f, n, forbidden, roots):
    key = f, n, forbidden, roots
    if key in PRODUCTS:
        return PRODUCTS[key]
    models, _, permutations = space(f, n, forbidden)
    sizes = {}
    counts = {k: [] for k in roots}
    universe = edges(f, n)
    for t in sorted({k[0] for k in roots}):
        m = (n + t) // 2
        sub = tuple(range(t)) + tuple(range(m, n))
        right_pos = [universe.index(tuple(sub[i] for i in e)) for e in edges(f, m)]
        h = len(edges(f, t))
        low = (1 << h) - 1
        left_mask = (1 << len(right_pos)) - 1
        start = right_pos[h]
        # The image of the second flag depends only on the root and these high bits.
        right = [
            sum(((w >> (p - start)) & 1) << i for i, p in enumerate(right_pos[h:], h))
            for w in range(1 << (len(universe) - start))
        ]
        lookup = {}
        for k in roots:
            if k[0] == t:
                d, index = flag_index(f, n, forbidden, *k)
                sizes[k] = d
                lookup[k[1]] = d, index
        for x in models:
            work = {r: {} for r in lookup}
            for w in permutations(x):
                r = w & low
                if r not in lookup:
                    continue
                d, index = lookup[r]
                i, j = index[w & left_mask], index[r | right[w >> start]]
                ij = i * d + j
                table = work[r]
                table[ij] = table.get(ij, 0) + 1
            for r, table in work.items():
                d = sizes[t, r]
                check(
                    all(table.get((ij % d) * d + ij // d) == a for ij, a in table.items()),
                    "product asymmetry",
                )
                counts[t, r].append(tuple(table.items()))
    PRODUCTS[key] = sizes, counts
    return sizes, counts


RANKS = {}


def psd(q):
    # Reuse only fully checked matrices during in-process mutation tests.
    # The caller has already checked every type, dimension and symmetry.
    key = tuple(map(tuple, q))
    if key in RANKS:
        return RANKS[key]
    # Bareiss form of symmetric elimination. The pivot in the unscaled
    # Schur complement is pivot divided by the previous nonzero minor.
    a = [row[:] for row in q]
    n = len(a)
    prev, rank = 1, 0
    for k in range(n):
        pivot = a[k][k]
        check(pivot >= 0, "negative pivot")
        if pivot == 0:
            check(not any(a[k][k + 1 :]), "zero pivot with live row")
            continue
        rank += 1
        for i in range(k + 1, n):
            for j in range(i, n):
                value, rem = divmod(a[i][j] * pivot - a[k][i] * a[k][j], prev)
                check(rem == 0, "inexact Bareiss step")
                a[i][j] = value
        prev = pivot
    RANKS[key] = rank
    return rank


def outdegrees(n, x):
    d = [0] * n
    for bit, (i, j) in enumerate(edges("tournament", n)):
        d[i if (x >> bit) & 1 else j] += 1
    return sorted(d)


NAMES = (
    "Mantel",
    "C3",
    "two_triples",
    "E5",
    "E7",
    "G3",
    "P7",
    "other7",
    "sandwich",
    "twotop",
    "cone",
    "Reg7",
)


def specification(name):
    # Independent pins for every mathematical definition, including unions.
    if name == "Mantel":
        return "graph", 3, ((3, 7),), 2, (1,)
    if name == "C3":
        return "tournament", 3, (), 3, (2,)
    if name == "two_triples":
        return "3graph", 4, (), 4, (3,)
    f = "tournament"
    m = 5 if name in ("E5", "sandwich", "twotop", "cone") else 7
    reps, _, relabel = space(f, m)
    if name in ("E5", "E7"):
        targets = tuple(x for x in reps if len({d % 2 for d in outdegrees(m, x)}) == 1)
    elif name in ("Reg7", "other7", "P7"):
        regular = tuple(x for x in reps if outdegrees(m, x) == [3] * 7)

        def cyclic(distances):
            return min(
                relabel(sum(1 << i for i, (a, b) in enumerate(edges(f, 7)) if b - a in distances))
            )

        paley, carousel = cyclic({1, 2, 4}), cyclic({1, 2, 3})
        targets = {
            "Reg7": regular,
            "P7": (paley,),
            "other7": tuple(x for x in regular if x not in (paley, carousel)),
        }[name]
    elif name == "G3":
        # Pivot then red, blue, red, blue, red, blue. Reverse mixed pairs.
        colors = (None, "r", "b", "r", "b", "r", "b")
        x = sum(
            1 << k
            for k, (a, b) in enumerate(edges(f, 7))
            if (colors[b] == "r" if a == 0 else colors[a] == colors[b])
        )
        targets = (min(relabel(x)),)
    else:
        scores = {"sandwich": [0, 2, 2, 2, 4], "twotop": [1, 1, 1, 3, 4], "cone": [1, 1, 2, 2, 4]}[
            name
        ]
        targets = tuple(x for x in reps if outdegrees(m, x) == scores)
        check(len(targets) == 1, "ambiguous pattern")
    return f, 7, (), m, targets


def density_counts(f, n, models, m, targets):
    # Numerators with denominator n!, evaluated independently of flag products.
    if m == n:
        return [math.factorial(n) * int(x in targets) for x in models]
    _, _, relabel = space(f, m)
    hits = set()
    for x in targets:
        hits.update(relabel(x))
    sets = list(itertools.combinations(range(n), m))
    scale = math.factorial(n) // len(sets)
    return [scale * sum(induced(f, x, n, s) in hits for s in sets) for x in models]


def expected_roots(name, f, n, forbidden):
    lengths = (5,) if name == "Reg7" else range(n % 2, n, 2)
    if name == "two_triples":
        lengths = (2,)
    return tuple((t, x) for t in lengths for x in space(f, t, forbidden)[0])


def circular_count(m, targets):
    # Ordered diameters. Endpoints are independent fair bits.
    _, _, perm = space("tournament", m)
    good = set()
    for x in targets:
        good.update(perm(x))
    cnt = 0
    for signs in itertools.product(range(2), repeat=m):
        word = sum(
            1 << b for b, (i, j) in enumerate(edges("tournament", m)) if signs[i] == signs[j]
        )
        cnt += int(word in good)
    return Fraction(cnt, 1 << m)


def occupancies(m, n):
    if n == 1:
        yield (m,)
    else:
        for i in range(m + 1):
            for rest in occupancies(m - i, n - 1):
                yield (i,) + rest


def natural_power(x, n):
    check(integer(n) >= 0, "exponent")
    return math.prod(itertools.repeat(x, n))


def parity_lower(m, weights, template):
    # Random tournaments inside each block, fixed arcs between blocks.
    n = len(weights)
    incoming = [[] for _ in weights]
    for b, (i, j) in enumerate(edges("tournament", n)):
        if (template >> b) & 1:
            incoming[j].append(i)
        else:
            incoming[i].append(j)
    ans = 0
    for s in occupancies(m, n):
        terms = math.factorial(m) // math.prod(map(math.factorial, s))
        for j, a in enumerate(s):
            if not a:
                continue
            required = (m - 1) // 2 - sum(s[k] for k in incoming[j])
            if (a * required - math.comb(a, 2)) % 2:
                break
            terms *= natural_power(weights[j], a) * 2
        else:
            ans += terms
    return Fraction(ans, natural_power(2 * sum(weights), m))


def lower(name):
    if name in ("G3", "Reg7"):
        return circular_count(7, specification(name)[-1])
    if name in ("P7", "other7"):
        # Transversal or all in one part. Verify that no proper nontrivial
        # homogeneous set permits another kind of occupancy.
        (target,) = specification(name)[-1]
        f = "tournament"
        for size in range(2, 7):
            for sub in itertools.combinations(range(7), size):
                check(
                    any(
                        len({induced(f, target, 7, (x, j)) for x in sub}) > 1
                        for j in range(7)
                        if j not in sub
                    ),
                    "nonprime",
                )
        return Fraction(math.factorial(7), natural_power(7, 7) - 7)
    if name == "E5":
        return parity_lower(5, (233, 1392, 9730, 77290, 9730, 1392, 233), 0)
    if name == "E7":
        return parity_lower(7, (14794, 7179, 56054, 7179, 14794), 64)
    if name == "sandwich":
        weights = [265, 1582, 11000, 74306, 11000, 1582, 265]
        x = Fraction(0)
        ans = 0
        for w in weights:
            y = Fraction(w, sum(weights))
            z = 1 - x - y
            ans += (
                5 * x * z * y * y * y
                + Fraction(5, 8) * (x + z) * natural_power(y, 4)
                + Fraction(5, 128) * natural_power(y, 5)
            )
            x += y
        return ans
    if name in ("twotop", "cone"):
        x = Fraction(317488 if name == "twotop" else 200258, 1000000)
        y = 1 - x
        if name == "twotop":
            p = (
                Fraction(5, 2) * x * x * natural_power(y, 3)
                + Fraction(5, 8) * x * natural_power(y, 4)
                + Fraction(5, 128) * natural_power(y, 5)
            )
        else:
            strong = [w for w in space("tournament", 4)[0] if outdegrees(4, w) == [1, 1, 2, 2]]
            p = 5 * x * natural_power(y, 4) * circular_count(4, strong)
        return p * Fraction(
            natural_power(x.denominator, 5),
            natural_power(x.denominator, 5) - natural_power(x.numerator, 5),
        )
    if name == "two_triples":
        triples = edges("3graph", 4)
        pairs = edges("graph", 4)
        count = 0
        for bits in itertools.product(range(2), repeat=6):
            num = sum(
                sum(bits[pairs.index(p)] for p in itertools.combinations(e, 2)) % 2 for e in triples
            )
            count += int(num == 2)
        return Fraction(count, 64)
    if name == "C3":
        return Fraction(len(set(space("tournament", 3)[2](2))), 8)
    return Fraction(1, 2)


def stability(q, D, models, slack, scale):
    # The first block dominates a specific fourth-moment penalty.
    f = "tournament"
    d, labels = flag_index(f, 7, (), 1, 0)
    contrasts = [set() for _ in range(d)]
    for mask, i in labels.items():
        deg = sum(induced(f, mask, 4, (0, v)) for v in range(1, 4))
        contrasts[i].add(3 if deg in (0, 3) else -1)
    check(all(len(v) == 1 for v in contrasts), "contrast ill-defined")
    w = [next(iter(v)) for v in contrasts]
    psd([[1000 * z - D * w[i] * w[j] for j, z in enumerate(row)] for i, row in enumerate(q)])
    diamonds = {x for x in range(64) if outdegrees(4, x) in ([0, 2, 2, 2], [1, 1, 1, 3])}
    for x, s in zip(models, slack):
        bad = any(induced(f, x, 7, sub) in diamonds for sub in itertools.combinations(range(7), 4))
        check((s == 0) == (not bad), "local transitivity")
        check(125 * s >= int(bad) * scale, "stability slack")


def comparisons(name, m, L, U):
    # Arithmetic checks on the published thresholds and the deductions in
    # the report. The external theorems are not premises of the SOS proof.
    if name == "G3":
        check(Fraction(7, 32) - U == Fraction(7, 64), "pivot bound")
    if name in ("P7", "other7"):
        check(64 * U < 1, "regular comparator")
    if name == "P7":
        check(Fraction(120, 19607) - U > Fraction(3099, 10000000000), "deletion bound")
        check(U - L < Fraction(2151, 1000000000000), "Paley gap")
    if name in ("E5", "E7", "sandwich"):
        # x^m - x^(-m) is increasing for positive x. Truncate exp(1) below.
        x = sum(Fraction(1, math.factorial(j)) for j in range(21))
        c = Fraction(math.factorial(m), natural_power(2 * m, m)) * (
            natural_power(x, m) - natural_power(Fraction(x.denominator, x.numerator), m) - 2 * m
        )
        gain = {"E5": 6817091, "E7": 2232008, "sandwich": 7400412}[name]
        check(c - U > Fraction(gain, 100000000), "parity bound")
    if name == "E5":
        check(Fraction(15668, 160000) - U > Fraction(821, 100000000), "floating comparator")
        check(L > Fraction(717435971, 16 * 458066416), "five-set witness")
    if name == "E7":
        check(L > Fraction(71, 4096), "seven-set witness")
    if name in ("twotop", "cone"):
        # Use a lower enclosure for the positive quadratic term and an
        # upper enclosure for the cube root in the negative linear term.
        a = Fraction(14422495703074, 10000000000000)
        b = a + Fraction(1, 10000000000000)
        check(a * a * a < 3 < b * b * b, "cube root")
        gain = 26437451 if name == "twotop" else 18796375
        check(Fraction(5, 16) * (8 - 9 * b + 3 * a * a) - U > Fraction(gain, 100000000),
              "diamond deletion bound")


def verify(name, cert):
    check(name in NAMES, "unregistered problem")
    keys(cert, "version name family N H F D U models blocks")
    check(integer(cert["version"]) == 1 and cert["name"] == name, "identity")
    f, n, forbidden, m, targets = specification(name)
    check(cert["family"] == f and integer(cert["N"]) == n, "family or order")
    H = tuple(pattern(f, p, m) for p in array(cert["H"], len(targets)))
    check(H == targets, "target mismatch")
    F = tuple(
        (k, pattern(f, p, k)) for p, (k, _) in zip(array(cert["F"], len(forbidden)), forbidden)
    )
    check(F == forbidden, "forbidden mismatch")
    D = integer(cert["D"])
    check(D > 0, "matrix denominator")
    U = rational(cert["U"])
    check(0 <= U <= 1, "bound range")
    models, total, _ = space(f, n, F)
    receipt = array(cert["models"], len(models))
    for x, row in zip(models, receipt):
        mask, aut, slack = map(integer, array(row, 3))
        check((mask, aut) == (x, models[x]), "model mismatch")
        check(slack >= 0, "negative slack receipt")
    roots = expected_roots(name, f, n, F)
    blocks = array(cert["blocks"], len(roots))
    sizes, counts = products(f, n, F, roots)
    matrices = {}
    for k, block in zip(roots, blocks):
        keys(block, "type Q")
        check(pattern(f, block["type"], k[0]) == k[1], "type mismatch")
        d = sizes[k]
        q = array(block["Q"], d)
        for i, row in enumerate(q):
            for j, x in enumerate(array(row, d)):
                integer(x)
                if j < i:
                    check(q[j][i] == x, "asymmetric matrix")
        matrices[k] = q
    ranks = [psd(q) for q in matrices.values()]
    score = [D * a for a in density_counts(f, n, models, m, H)]
    for k, q in matrices.items():
        flat = list(itertools.chain.from_iterable(q))
        for i, row in enumerate(counts[k]):
            score[i] += sum(flat[j] * c for j, c in row)
    den = D * math.factorial(n)
    slack = [U.numerator * den - U.denominator * s for s in score]
    check(min(slack) >= 0, "inequality")
    check(slack == [row[2] for row in receipt], "slack mismatch")
    margin = int(name not in ("Mantel", "C3", "two_triples", "Reg7", "G3"))
    check(U == Fraction(max(score) + margin, den), "bound normalization")
    if name == "G3":
        stability(matrices[1, 0], D, models, slack, den * U.denominator)
    L = lower(name)
    check(0 <= L <= U and (margin or L == U), "construction")
    comparisons(name, m, L, U)
    return "%s U=%s L=%s models=%d labeled=%d rank/dim=%s min_slack=%s tight=%d" % (
        name,
        U,
        L,
        len(models),
        total,
        ",".join("%d/%d" % (r, sizes[k]) for k, r in zip(roots, ranks)),
        Fraction(min(slack), den * U.denominator),
        slack.count(0),
    )


def read(name):
    path = (__file__.rpartition("/")[0] or ".") + "/certificates/" + name + ".json"
    with open(path, "rb") as f:
        return f.read()


def main():
    selftest()
    for name in NAMES:
        raw = read(name)
        print(verify(name, parse(raw)), "sha256=" + hashlib.sha256(raw).hexdigest())
    print("G3 stability OK  rank-one weight=1/1000 diamond penalty=1/125")
    print("PASS", len(NAMES), "certificates")


if __name__ == "__main__":
    main()
