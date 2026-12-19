"""Check sparse rational proofs without importing the basis constructor."""

from collections import Counter
from copy import deepcopy
from fractions import Fraction
from itertools import combinations, permutations, product
from math import factorial

ORIGIN = (0, 0, 0)
ONE = ((ORIGIN, Fraction(1)),)
ORDERS = ("lex", "grlex", "grevlex")
SECTIONS = {"circle", "twisted", "twisted_curve", "viviani", "stewart"}
AMBIGUOUS = {"ambiguity", "ambiguity_pair"}
BLOWUP = {"blowup", "blowup_scaled"}
UNITS = {"unit_chain", "unit_sum"}
FAMILIES = SECTIONS | AMBIGUOUS | BLOWUP | UNITS | {"rational"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def fields(obj, *keys):
    require(type(obj) is dict and obj.keys() == set(keys), "unexpected fields")


def vector(items, size):
    require(type(items) is list and len(items) == size, "wrong vector dimension")
    return [read(item) for item in items]


def read(raw):
    """A polynomial is an immutable tuple of (exponent, rational) pairs."""
    require(type(raw) is list, "polynomial type")
    terms = []
    for row in raw:
        require(type(row) is list and len(row) == 5 and
                all(type(t) is int for t in row), "term encoding")
        x, y, z, n, d = row
        e = (x, y, z)
        require(min(e) >= 0 and n != 0 and d > 0, "invalid term")
        require(not terms or terms[-1][0] > e, "term order or duplicate")
        q = Fraction(n, d)
        require(q.denominator == d, "unreduced coefficient")
        terms.append((e, q))
    return tuple(terms)


def collect(terms):
    acc = {}
    for e, c in terms:
        acc[e] = acc.get(e, 0) + c
    return tuple((e, acc[e]) for e in sorted(acc, reverse=True) if acc[e])


def literal(*terms):
    return collect((tuple(word.count(v) for v in "xyz"), Fraction(c))
                   for c, word in terms)


# Pin non-geometric systems independently of the producer. The section
# checks below pin their own inputs before forming the Sylvester matrices.
SYSTEMS = {
    "ambiguity": [literal((1, "xxy"), (-1, "")), literal((1, "xyy"), (-1, "x"))],
    "ambiguity_pair": [literal((1, "xy"), (-1, "z")), literal((1, "xz"), (-1, "y"))],
    "blowup": [literal((1, "xx"), (-2, "")), literal((1, "yy"), (-3, "")),
               literal((1, "zz"), (1, "x"), (1, "y"), (-5, ""))],
    "blowup_scaled": [literal((1, "xx"), (-3, "")), literal((1, "yy"), (-2, "")),
                      literal((1, "zz"), (-2, "x"), (-3, "y"), (-1, ""))],
    "unit_chain": [literal((1, "xy"), (-1, "")), literal((1, "yz"), (-1, "")),
                   literal((1, "x"), (-1, "z"), (-1, ""))],
    "unit_sum": [literal((1, "xx"), (1, "yy"), (-1, "")),
                 literal((1, "x"), (1, "y"), (-1, "")), literal((1, "xy"), (-1, ""))],
    "rational": [literal((Fraction(1, 2), "xx"), (Fraction(-1, 3), "y"),
                         (Fraction(1, 5), "")),
                 literal((Fraction(1, 3), "xy"), (Fraction(-1, 7), "z"))],
}


def plus(a, b):
    return tuple(i + j for i, j in zip(a, b))


def minus(a, b):
    return tuple(i - j for i, j in zip(a, b))


def divides(a, b):
    return all(i <= j for i, j in zip(a, b))


def dot(q, generators):
    require(len(q) == len(generators), "cofactor count")
    return collect((plus(a, b), u * v)
                   for h, g in zip(q, generators) for a, u in h for b, v in g)


def weight(order, e):
    if order == "lex":
        return e
    if order == "grlex":
        return (sum(e), *e)
    if order == "grevlex":
        x, y, z = e
        return (x + y + z, -z, -y, -x)
    raise ValueError("unknown order")


def head(order, poly):
    return max(poly, key=lambda t: weight(order, t[0]))


def remainder(order, poly, divisors):
    """Cancel the largest pending monomial by the first applicable divisor."""
    pivots = [(head(order, g), g) for g in divisors]
    pending = dict(poly)
    answer = []
    while pending:
        m = max(pending, key=lambda e: weight(order, e))
        c = pending.pop(m)
        for (lm, lc), g in pivots:
            if divides(lm, m):
                shift, factor = minus(m, lm), c / lc
                for t, a in g:
                    if t != lm:
                        e = plus(t, shift)
                        pending[e] = pending.get(e, 0) - factor * a
                        if not pending[e]:
                            del pending[e]
                break
        else:
            answer.append((m, c))
    return tuple(sorted(answer, reverse=True))


def reduced(order, basis):
    heads = [head(order, g) for g in basis]
    require(all(c == 1 for _, c in heads), "nonmonic basis")
    keys = [weight(order, e) for e, _ in heads]
    require(keys == sorted(keys, reverse=True), "basis order")
    for i, g in enumerate(basis):
        for j, (e, _) in enumerate(heads):
            if i != j:
                require(all(not divides(e, t) for t, _ in g), "reducible basis term")
    return [e for e, _ in heads]


def transform(matrix, left, right):
    require(type(matrix) is list and len(matrix) == len(left), "matrix shape")
    for h, raw in zip(left, matrix):
        require(h == dot(vector(raw, len(right)), right), "ideal inclusion")


def check_pairs(order, basis, leads, pairs):
    count = len(basis)
    require(type(pairs) is list and len(pairs) == count * (count - 1) // 2,
            "incomplete pair list")
    for (i, j), cert in zip(combinations(range(count), 2), pairs):
        fields(cert, "i", "j", "s", "q")
        require(type(cert["i"]) is type(cert["j"]) is int and
                (cert["i"], cert["j"]) == (i, j), "pair indices")
        lcm = tuple(map(max, leads[i], leads[j]))
        s = collect((plus(minus(lcm, leads[k]), e), sign * c)
                    for k, sign in ((i, 1), (j, -1)) for e, c in basis[k])
        require(read(cert["s"]) == s, "S-polynomial")
        q = vector(cert["q"], count)
        require(dot(q, basis) == s, "S-cofactor residual")
        require(not remainder(order, s, basis), "nonzero critical remainder")
        # An arbitrary ideal representation by itself would be tautological.
        for h, lm in zip(q, leads):
            for e, _ in h:
                require(weight(order, plus(e, lm)) < weight(order, lcm),
                        "S-representation violates the lcm bound")


def specialize(p, power):
    """Substitute y=x**power, leaving x and z free."""
    return collect(((i + power * j, 0, k), c) for (i, j, k), c in p)


def sylvester(f, g, axis):
    """Leibniz expansion with polynomial entries, eliminating x or y. Matrix size <= 5."""
    columns = []
    for p in (f, g):
        require(p, "zero Sylvester input")
        degree = max(e[axis] for e, _ in p)
        require(degree > 0, "degree drop")
        columns.append([tuple((e[:axis] + (0,) + e[axis + 1:], c)
                              for e, c in p if e[axis] == i)
                        for i in range(degree, -1, -1)])
    matrix = []
    for a, b in (columns, columns[::-1]):
        for k in range(len(b) - 1):
            matrix.append([()] * k + a + [()] * (len(b) - 2 - k))
    terms = []
    for perm in permutations(range(len(matrix))):
        factors = [row[j] for row, j in zip(matrix, perm)]
        if not all(factors):
            continue
        inv = sum(a > b for a, b in combinations(perm, 2))
        p = ONE
        for factor in factors:
            p = dot([p], [factor])
        terms.extend((e, (-1) ** inv * c) for e, c in p)
    return collect(terms)


def elimination(name, inputs, basis, claimed):
    pure = [g for g in basis if all(not (e[0] or e[1]) for e, _ in g)]
    if name == "twisted_curve":
        require(inputs == [literal((1, "y"), (-1, "xx")),
                           literal((1, "z"), (-1, "xxx"))], "curve inputs")
        require(not pure and read(claimed) == (), "uncut curve elimination")
        return
    if name == "circle":
        require(inputs == [literal((1, "yy"), (1, "zz"), (-5, "")),
                           literal((1, "yz"), (-2, ""))], "circle inputs")
        det = sylvester(*inputs, 1)
    elif name == "twisted":
        require(inputs == [literal((1, "y"), (-1, "xx")),
                           literal((1, "z"), (-1, "xxx")),
                           literal((1, "x"), (1, "y"), (1, "z"), (-1, ""))],
                "twisted section inputs")
        det = sylvester(specialize(inputs[1], 2), specialize(inputs[2], 2), 0)
    elif name == "stewart":
        legs = [(0, 0, 18), (1, 0, 15), (0, 1, 13), (2, 1, 9), (2, 0, 14), (1, 2, 7)]
        spheres = [literal((1, "xx"), (1, "yy"), (1, "zz"), (-2*a, "x"),
                           (-2*b, "y"), (a*a + b*b - d, "")) for a, b, d in legs]
        require(inputs == spheres, "leg constraints")
        dx, dy = [collect(p + tuple((e, -c) for e, c in inputs[0]))
                  for p in inputs[1:3]]
        det = sylvester(sylvester(inputs[0], dx, 0), dy, 1)
    else:
        require(inputs == [literal((1, "xx"), (1, "yy"), (1, "zz"), (-4, "")),
                           literal((1, "xx"), (1, "yy"), (-2, "x")),
                           literal((1, "y"), (-1, "x"))], "Viviani section inputs")
        det = sylvester(specialize(inputs[0], 1), specialize(inputs[1], 1), 0)
    require(det and len(pure) == 1, "missing eliminant")
    scale = {"circle": 1, "twisted": 1, "stewart": 16, "viviani": 4}[name]
    require(det[0][1] == scale, "unexpected Sylvester leading coefficient")
    monic = tuple((e, c / scale) for e, c in det)
    require(monic == read(claimed) == pure[0], "resultant / elimination mismatch")


def permute_test(poly, expected, order, basis):
    for seq in permutations(basis):
        require(remainder(order, poly, seq) == expected, "normal form mismatch")


def obstruction(witness, order, inputs):
    fields(witness, "h", "q", "remainders")
    h = read(witness["h"])
    require(h and dot(vector(witness["q"], len(inputs)), inputs) == h,
            "invalid ideal member")
    a, b = vector(witness["remainders"], 2)
    require(a and a != b and a == remainder(order, h, inputs)
            and b == remainder(order, h, inputs[::-1]), "ambiguous remainders")
    return h


def check(row):
    fields(row, "id", "family", "order", "inputs", "basis", "forward", "backward",
           "pairs", "probes", "degree", "bits", "ambiguity", "eliminant")
    name, order = row["family"], row["order"]
    require(type(name) is str and name in FAMILIES and order in ORDERS and
            row["id"] == f"{name}/{order}", "unknown system")
    require(all(type(row[k]) is list and row[k] for k in ("inputs", "basis", "probes")),
            "empty system or test set")
    inputs = [read(p) for p in row["inputs"]]
    basis = [read(p) for p in row["basis"]]
    require(all(inputs) and all(basis), "zero generator")
    leads = reduced(order, basis)
    transform(row["forward"], basis, inputs)
    transform(row["backward"], inputs, basis)
    check_pairs(order, basis, leads, row["pairs"])
    for f in inputs:
        require(not remainder(order, f, basis), "input membership")
    if name in SYSTEMS:
        require(inputs == SYSTEMS[name], "wrong system for family")
    require((basis == [ONE]) == (name in UNITS), "unit ideal")
    seen = set()
    for i, probe in enumerate(row["probes"]):
        fields(probe, "f", "r")
        f, r = read(probe["f"]), read(probe["r"])
        require(f and f not in seen, "empty or repeated probe")
        seen.add(f)
        require(bool(r) == (i > 0 and name not in UNITS), "unexpected probe membership")
        permute_test(f, r, order, basis)
    require(len(seen) == 3, "expected member and two probes")
    if name in AMBIGUOUS:
        h = obstruction(row["ambiguity"], order, inputs)
        require(h == read(row["probes"][0]["f"]), "missing ambiguity probe")
    else:
        require(row["ambiguity"] is None, "unexpected ambiguity")
    if order == "lex" and name in SECTIONS:
        elimination(name, inputs, basis, row["eliminant"])
    else:
        require(row["eliminant"] is None, "unexpected eliminant")
    degree = max(sum(e) for g in basis for e, _ in g)
    bits = max(max(c.numerator.bit_length(), c.denominator.bit_length())
               for g in basis for _, c in g)
    require(type(row["degree"]) is type(row["bits"]) is int and
            (degree, bits) == (row["degree"], row["bits"]), "basis statistics")
    return Counter(systems=1, pairs=len(row["pairs"]), probes=len(row["probes"]),
                   permutations=factorial(len(basis)) * len(row["probes"]),
                   obstructions=int(name in AMBIGUOUS), unit_proofs=int(name in UNITS),
                   eliminations=int(order == "lex" and name in SECTIONS))


def check_all(rows):
    """Compare orders on the identical input tuple, using each destination order."""
    totals = Counter()
    index = {}
    for row in rows:
        totals.update(check(row))
        index[row["family"], row["order"]] = row
    require(len(index) == len(rows) and set(index) == set(product(FAMILIES, ORDERS)),
            "missing or duplicate family/order")
    for family in sorted(FAMILIES):
        lex = index[family, "lex"]
        rev = index[family, "grevlex"]
        if family in BLOWUP:
            for metric in ("degree", "bits"):
                require(lex[metric] > rev[metric], "missing strict blowup")
        for src, dst in permutations(ORDERS, 2):
            a, b = index[family, src], index[family, dst]
            require(a["inputs"] == b["inputs"], "different inputs")
            target = [read(p) for p in b["basis"]]
            for p in a["basis"]:
                require(not remainder(dst, read(p), target), "different ideals")
                totals["cross_reductions"] += 1
    return totals


def mutations(rows):
    """Exercise proof checks in memory, bypassing hashes and regeneration."""
    def damaged(poly):
        if not poly:
            return [[0, 0, 0, 1, 1]]
        clone = deepcopy(poly)
        clone[0][3] *= -1
        return clone

    for row in rows:
        # Flip a coefficient without breaking the sparse encoding.
        paths = [("inputs", 0), ("basis", 0), ("forward", 0, 0), ("backward", 0, 0)]
        paths.extend(("probes", i, "r") for i in range(len(row["probes"])))
        for i in range(len(row["pairs"])):
            paths.extend([("pairs", i, "s"), ("pairs", i, "q", 0)])
        if row["eliminant"] is not None:
            paths.append(("eliminant",))
        if row["ambiguity"]:
            paths.extend([("ambiguity", "h"), ("ambiguity", "q", 0),
                          ("ambiguity", "remainders", 0), ("ambiguity", "remainders", 1)])
        for path in paths:
            bad = deepcopy(row)
            obj = bad
            for k in path[:-1]:
                obj = obj[k]
            obj[path[-1]] = damaged(obj[path[-1]])
            yield (row["id"], path), bad
        for k in ("degree", "bits"):
            yield (row["id"], k), {**row, k: row[k] + 1}
        if row["pairs"]:
            yield "omitted pair", {**row, "pairs": row["pairs"][1:]}
            bad = deepcopy(row)
            bad["pairs"][0]["j"] = 0
            yield "wrong index", bad

    original = next(r for r in rows if r["id"] == "ambiguity/lex")
    yield "repeated probe", {**original, "probes": original["probes"][:1] * 3}
    unit = next(r for r in rows if r["id"] == "unit_sum/lex")
    yield "relabeled system", {**unit, "id": "unit_chain/lex", "family": "unit_chain"}
    for field, bad_value in enumerate((-1, True, 0.0, 0, -1)):
        bad = deepcopy(original)
        bad["basis"][0][0][field] = bad_value
        yield "invalid term", bad
    bad = deepcopy(original)
    bad["basis"][0].append(bad["basis"][0][-1])
    yield "duplicate term", bad
    bad = deepcopy(original)
    bad["basis"][0] += original["basis"][1]
    bad["basis"][0].sort(reverse=True)
    yield "reducible tail", bad

    # The two original generators are monic and interreduced. Supply both
    # identity matrices and a true but vacuous representation S = y*f1 - x*f2.
    # Their critical remainder x^2-y still rules them out.
    one = [[0, 0, 0, 1, 1]]
    identity = [[one, []], [[], one]]
    pair = {"i": 0, "j": 1, "s": [[2, 0, 0, 1, 1], [0, 1, 0, -1, 1]],
            "q": [[[0, 1, 0, 1, 1]], [[1, 0, 0, -1, 1]]]}
    yield "non-basis", {**original, "basis": original["inputs"], "pairs": [pair],
                        "forward": identity, "backward": identity}

    # Even on a genuine basis, the defining two-term identity has terms
    # at the lcm itself and cannot serve as a standard representation.
    bad = deepcopy(original)
    a, b = [head("lex", read(g))[0] for g in bad["basis"]]
    lcm = tuple(map(max, a, b))
    bad["pairs"][0]["q"] = [[[*minus(lcm, a), 1, 1]], [[*minus(lcm, b), -1, 1]]]
    yield "vacuous representation", bad
