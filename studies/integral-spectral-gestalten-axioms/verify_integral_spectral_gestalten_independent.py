"""Independent finite checks. Run directly, without data files or helper modules."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product


def demand(test, *detail):
    if not test:
        raise ArithmeticError(detail)


# Polynomial representatives are base-p integers, with t encoded by p.
# Multiplication of monics, in order of increasing degree, builds the
# factor table. No Euclidean gcd or factorization library is used.
class FieldTable:
    def __init__(self, p, bound):
        self.p = p
        self.coeff = {0: ()}
        self.support = {1: Counter()}
        self.degree = {0: -1}
        for x in range(1, p ** (bound + 1)):
            q, r = divmod(x, p)
            self.coeff[x] = (r,) + self.coeff[q]
            self.degree[x] = self.degree[q] + 1
        for d in range(bound + 1):
            for i in range(1, d // 2 + 1):
                for a, b in product(self.monics(i), self.monics(d - i)):
                    ab = self.convolution(a, b)
                    factors = self.support[a] + self.support[b]
                    demand(self.support.setdefault(ab, factors) == factors, "factor table")
            for f in self.monics(d):
                self.support.setdefault(f, Counter([f]))
                for unit in range(2, p):
                    self.support[self.pack(unit * c for c in self.coeff[f])] = self.support[f]

    def monics(self, degree):
        start = self.p ** degree
        return range(start, start + start)

    def pack(self, coeff):
        return sum(c % self.p * self.p ** i for i, c in enumerate(coeff))

    def add(self, a, b):
        aa, bb = self.coeff[a], self.coeff[b]
        return self.pack(x + y for x, y in zip(aa + (0,) * len(bb), bb + (0,) * len(aa)))

    def convolution(self, a, b, alternating=False):
        aa, bb = self.coeff[a], self.coeff[b]
        slots = [0] * (len(aa) + len(bb))
        for i, x in enumerate(aa):
            for j, y in enumerate(bb):
                slots[i + j] += x * y * (i - j if alternating else 1)
        return self.pack(slots[1:] if alternating else slots)

    def order(self, value, prime):
        # Repeatedly remove a monic prime by cancelling leading terms.
        demand(value > 0 and self.degree[prime] > 0, "valuation domain")
        g = self.coeff[prime]
        v = 0
        while value:
            work = []
            while value:
                value, low = divmod(value, self.p)
                work.append(low)
            quotient = 0
            for shift in range(len(work) - len(g), -1, -1):
                scale = work[shift + len(g) - 1]
                quotient = self.p * quotient + scale
                for k, c in enumerate(g):
                    work[shift + k] = (work[shift + k] - scale * c) % self.p
            if any(work):
                return v
            value = quotient
            v += 1
        raise ArithmeticError("unexpected zero quotient")

    def mason(self, a, b):
        c = self.add(a, b)
        if not (a and b and c) or self.support[a].keys() & self.support[b].keys():
            return None
        places = self.support[a] + self.support[b] + self.support[c]
        total = sum(self.degree[f] for f in (a, b, c))
        height = max(self.degree[f] for f in (a, b, c))
        radical = sum(self.degree[g] for g in places)
        defect = sum((e - 1) * self.degree[g] for g, e in places.items())
        demand(total == radical + defect, "local lengths", self.p, a, b)
        w = self.convolution(a, b, True)
        demand(w == self.convolution(a, c, True) == self.convolution(c, b, True),
               "Wronskian orientation", a, b, c)
        demand((w == 0) == all(e % self.p == 0 for e in places.values()),
               "inseparability", self.p, a, b)
        if not w:
            return ("constant" if height == 0 else "inseparable", height, radical, defect)
        for g, e in places.items():
            order = self.order(w, g)
            demand(order >= e - 1 and (order > e - 1) == (e % self.p == 0),
                   "local ramification", g, e, order)
        dw = -1
        while w:
            dw += 1
            w //= self.p
        demand(defect <= dw <= total - height - 1 and height < radical,
               "Mason inequality", a, b, c, defect, dw, height, radical)
        finite, infinity = dw - defect, total - height - 1 - dw
        demand(height + finite + infinity == radical - 1, "slack")
        return ("sharp" if height + 1 == radical else "strict", height, radical, defect)


def sweep():
    counts = Counter()
    for p, bound in ((2, 5), (3, 3), (5, 2)):
        table = FieldTable(p, bound)
        for a, b in product(range(1, p ** (bound + 1)), repeat=2):
            witness = table.mason(a, b)
            counts[witness[0] if witness else "excluded"] += 1
    demand(all(counts[key] > 0 for key in ("strict", "sharp", "constant", "inseparable", "excluded")),
           "missing case", counts)
    demand(counts == {"constant": 14, "excluded": 6837, "inseparable": 78,
                      "sharp": 1146, "strict": 17670}, "enumeration", counts)
    return sorted(counts.items())


# Evaluate an edge on a column, via three elementary operations. Products
# are composed as maps. The two columns test equality of the full operators.
BASIS = ((1, 0), (0, 1))


def edge(x, y, a, z, column):
    u, v = column
    lower = u - y * v
    return (x * lower + (a - z) * v, lower)


def area(first, second):
    return first[0] * second[1] - first[1] * second[0]


def check_face():
    # Over Z, every degree in x,r,a,b,z is <=1 and in y,w <=2.
    # This grid certifies the residual by polynomial interpolation over Q.
    tests = 0
    for x, r, a, b, z in product(range(2), repeat=5):
        for y, w in product(range(3), repeat=2):
            d = (x - r) * (y - w) - (a - b)
            columns = []
            for u, v in BASIS:
                first = edge(x, y, a, z, (u, v))
                columns.append(first)
                lhs = edge(y, r, b, z, first)
                rhs = edge(w, r, a, z, edge(x, w, b, z, (u, v)))
                demand((lhs[0] - rhs[0], lhs[1] - rhs[1]) ==
                       (d * (u - (y + w) * v), -d * v), "H1 residual")
            demand(area(*columns) == z - a, "volume")
            tests += 1
    return tests


def transport(s, column, shift=0):
    # s denotes the Wronskian. Use exact interpolation *before* reduction.
    y, r = Fraction(1, s), shift - s
    first = edge(0, y, 1, 2, column)
    other = edge(0, 0, 0, 2, column)
    return (first, edge(y, r, 0, 2, column), other, edge(0, r, 1, 2, column),
            edge(y, r, 0, 2, first), edge(0, r, 1, 2, other))


def series(shift):
    # On the perturbed face each entry has powers of s in [-2,1].
    # Reconstruct the four coefficients via Lagrange interpolation.
    nodes = (-2, -1, 1, 2)
    blocks = [{} for _ in range(6)]
    for s in nodes:
        poly = [Fraction(s * s)]
        for t in nodes:
            if t != s:
                poly = [(left - t * right) / (s - t)
                        for left, right in zip([Fraction(0)] + poly, poly + [Fraction(0)])]
        for col, unit in enumerate(BASIS):
            for block, pair in zip(blocks, transport(s, unit, shift)):
                for row, entry in enumerate(pair):
                    for power, coef in enumerate(poly, -2):
                        key = row, col, power
                        block[key] = block.get(key, 0) + coef * entry
    for block in blocks:
        demand(all(c.denominator == 1 for c in block.values()), "nonintegral coefficient")
    return [{k: int(c) for k, c in block.items() if c} for block in blocks]


def image_dimension(columns, p):
    pivots = {}
    for original in columns:
        vector = original.copy()
        while vector:
            pos = min(vector)
            if pos not in pivots:
                unit = pow(vector[pos], -1, p)
                pivots[pos] = {j: (x * unit) % p for j, x in vector.items()}
                break
            scale = vector[pos]
            for j, x in pivots[pos].items():
                value = (vector.get(j, 0) - scale * x) % p
                if value:
                    vector[j] = value
                else:
                    vector.pop(j, None)
    return len(pivots)


def quotient_columns(modulus, seed, count, p, step=1):
    """Sparse columns of seed * t^(j*step) via the companion action."""
    n = len(modulus) - 1
    demand(n >= 0 and modulus[-1] % p and step > 0, "invalid quotient")
    if n == 0:
        return [{} for _ in range(count)]
    inv = pow(modulus[-1], -1, p)

    def shift(v, constant=0):
        carry = v[-1] * inv
        return tuple((x - carry*y) % p for x, y in zip((constant,) + v[:-1], modulus))

    v = (0,) * n
    for c in reversed(seed):
        v = shift(v, c)
    columns = []
    for _ in range(count):
        columns.append({i: x for i, x in enumerate(v) if x})
        for _ in range(step):
            v = shift(v)
    return columns


def nilradical_test(field, a, b, w, first_nullity=None):
    # Compute the Frobenius kernel in the actual marked polynomial
    # quotient. Independently construct the map from the leg, and test
    # both inclusions by composition and dimension, including W a unit.
    p, coeff = field.p, field.coeff
    c = field.add(a, b)
    factors = field.support[a] + field.support[b] + field.support[c]
    demand(a and b and c and w and not (field.support[a].keys() & field.support[b].keys()),
           "marked quotient domain")

    def multiply(indices):
        result = [1]
        for index in indices:
            updated = [0] * (len(result) + field.degree[index])
            for i, x in enumerate(result):
                for j, y in enumerate(coeff[index]):
                    updated[i+j] = (updated[i+j] + x*y) % p
            result = updated
        return result

    def annihilates(columns, vector):
        totals = Counter()
        for i, x in vector.items():
            for j, y in columns[i].items():
                totals[j] += x*y
        return all(v % p == 0 for v in totals.values())

    g = multiply((a, b, c))
    radical = multiply(factors)
    h = [g[-1]*x % p for x in multiply(q for q, m in factors.items() for _ in range(m-1))]
    n, d, defect = len(g)-1, field.degree[w], len(h)-1
    power = 1
    while power < n:
        power *= p
    frobenius = quotient_columns(g, (1,), n, p, power)
    images = quotient_columns(g, radical, d+1, p)
    demand(annihilates(images, dict(enumerate(coeff[w]))), "map descends modulo W")
    images.pop()
    demand(defect <= d, "quotient too small")
    kernel = quotient_columns(coeff[w], h, d-defect, p)
    demand(all(annihilates(frobenius, v) for v in images), "image is nilpotent")
    demand(all(annihilates(images, v) for v in kernel), "kernel contains H")
    demand(n - image_dimension(frobenius, p) == image_dimension(images, p) ==
           d - image_dimension(kernel, p) == defect, "marked quotient exactness")
    if first_nullity is not None:
        first = quotient_columns(g, (1,), n, p, p)
        demand(n - image_dimension(first, p) == first_nullity < defect,
               "one Frobenius can miss layers")
    return defect


def fixed_square(field):
    # All nonzero ordered pairs through degree two with W=2t. Observe
    # their union of places so even the stationary part of D is fixed.
    counts, places = Counter(), set()
    for a, b in product(range(1, 5**3), repeat=2):
        w = field.convolution(a, b, True)
        if w != 2*5:
            continue
        _, height, radical, defect = field.mason(a, b)
        demand(nilradical_test(field, a, b, w) == defect, "same leg, different targets")
        triple = (a, b, field.add(a, b))
        for g in triple:
            places.update(field.support[g])
        finite = 1 - defect
        infinity = sum(field.degree[g] for g in triple) - height - 2
        demand(height + finite + infinity == radical - 1, "fixed-square slack")
        counts[finite, infinity] += 1
    demand(len(places) == 7 and 5 in places and counts ==
           {(0, 0): 24, (0, 2): 36, (1, 0): 36, (1, 2): 24}, "fixed-square counts", counts)
    for p, degree, nullity in ((2, 5, 2), (3, 4, 2)):
        small = FieldTable(p, degree)
        a = p**degree
        demand(nilradical_test(small, a, 1, small.convolution(a, 1, True), nullity) == degree-1,
               "iterated Frobenius")
    a = 4 * 5**6
    w = field.convolution(a, 1, True)
    demand(w == field.convolution(5**5, 6, True) == 4 * 5**5, "same wild-row transport")
    demand(field.mason(a, 1) == ("sharp", 6, 7, 5)
           and nilradical_test(field, a, 1, w, 4) == 5
           and nilradical_test(field, 5**5, 6, w) == 4, "same leg, different nullities")


def jumps(block, depth, unit, p):
    # Put s = unit * t^depth. Clear poles and compute image dimensions
    # modulo t^k on the basis t^j e_i. A Smith exponent h contributes
    # max(0,k-h) to the dimension. Recover h by second differences.
    terms = [(row, col, power * depth, (coeff * pow(unit, power, p)) % p)
             for (row, col, power), coeff in block.items() if coeff % p]
    offset = max(0, -min(exp for _, _, exp, _ in terms))
    previous, slope, result = 0, 0, []
    for k in range(1, 2 * offset + 2 * depth + 3):
        columns = []
        for i, j in product(range(2), range(k)):
            column = {}
            for row, col, exp, c in terms:
                h = exp + offset + j
                if i == col and h < k:
                    at = row, h
                    column[at] = (column.get(at, 0) + c) % p
            columns.append({key: n for key, n in column.items() if n})
        dim = image_dimension(columns, p)
        demand(slope <= dim - previous <= 2, "nonconvex lengths")
        result.extend([k - 1 - offset] * (dim - previous - slope))
        slope, previous = dim - previous, dim
        if slope == 2:
            return tuple(result)
    raise ArithmeticError("rank loss")


def pole(depth, unit, p):
    face = series(0)
    demand(face[4] == face[5] == {(0, 0, 0): -1, (1, 0, 1): 1, (1, 1, 0): -2},
           "failed pole cancellation")
    observed = [jumps(block, depth, unit, p) for block in face]
    demand(observed == [(-depth, depth)] * 2 + [(0, 0)] * 4, "lattice paths", observed)
    broken = series(1)
    demand(broken[4] != broken[5] and jumps(broken[4], depth, unit, p) ==
           (-2 * depth, 2 * depth), "nonflat with unit volume")
    demand(jumps(broken[5], depth, unit, p) == (0, 0), "other path")
    if depth == 1:
        # Left multiplication by diag(s,1), up to a unit in that row.
        changed = {(row, col, k + int(row == 0)): v
                   for (row, col, k), v in face[0].items()}
        demand(jumps(changed, depth, unit, p) == (-1, 2), "determinant drift")
    return observed[0]


def wave():
    # Universal side-face and gauge identities. After multiplying both
    # gauge products by s^2 (1+s)^4, degrees in s,k are at most 7,4.
    # The vacuum equation follows already with denominator (1+s)^2.
    trials = 0
    for s, k in product(range(1, 9), range(2, 7)):
        h, c, z = Fraction(-s, 1 + s), Fraction(s, (1 + s) ** 2), 1 - k * k
        vac = (h, h, h + 1, h + 1)
        pot = (0, Fraction(1, s), 0, -s)
        raw, dressed = [], []
        for i, u in enumerate(vac):
            weight = k ** (i % 2) * (k - 1) ** (i // 2)
            raw.append((weight * (u + k), weight))
            v = edge(u, pot[i], c, z, raw[-1])
            dressed.append(tuple(Fraction(component, k) for component in v))
        for i, j, label in ((0, 1, 1), (2, 3, 1), (0, 2, 0), (1, 3, 0)):
            demand((vac[i] - pot[j]) * (vac[j] - pot[i]) == label - c, "side")
            for v in BASIS:
                through = edge(vac[i], vac[j], label, z, v)
                across = edge(vac[i], pot[i], c, z, v)
                demand(edge(vac[j], pot[j], c, z, through) ==
                       edge(pot[i], pot[j], label, z, across), "intertwining")
            demand(edge(vac[i], vac[j], label, z, raw[i]) == raw[j], "vacuum wave")
            demand(edge(pot[i], pot[j], label, z, dressed[i]) == dressed[j], "dressed wave")
            trials += 1
    # Recover residue and final value from cleared numerators at k=2.
    # The lower component at y has denominator s(1+s), and the final
    # vector has denominator (1+s)^2. Degrees after clearing are <=3.
    def at_zero(i):
        h = Fraction(-i, i + 1)
        c = Fraction(i, (i + 1) ** 2)
        lower = edge(h, Fraction(1, i), c, -3, (h + 2, 1))[1]
        last = edge(h + 1, -i, c, -3, (h + 3, 1))
        return (lower * i * (1 + i), *(x * (1 + i) ** 2 for x in last))

    values = zip(*(at_zero(i) for i in range(1, 5)))
    constant = tuple(4 * a - 6 * b + 4 * c - d for a, b, c, d in values)
    demand(constant == (-1, 6, 3), "residue and continuation", constant)
    return trials


def comparison(depth, unit, p, b):
    # Both P and Q sit in the same finite window t^-b P / t^b P.
    # Work with the actual first edge instead of its diagonal form.
    leg = series(0)[0]
    base = [{(i, j): 1} for i, j in product(range(2), range(b))]
    moved = []
    for source, shift in product(range(2), range(2 * b)):
        column = {}
        for (i, j, e), a in leg.items():
            degree = shift + depth * e
            if j == source and degree < b:
                demand(-b <= degree, "truncated a pole")
                column[i, degree] = a * pow(unit, e, p) % p
        moved.append(column)
    dim_q = image_dimension(moved, p)
    dim_sum = image_dimension(base + moved, p)
    image = dim_sum - dim_q
    target = 4 * b - dim_q
    demand((image, len(base) - target) == (depth, 0), "comparison", depth, b)
    for h in range(depth + 1):
        cropped = [v for v in base if min(v)[1] >= h]
        remainder = image_dimension(moved + cropped, p) - dim_q
        demand(image - remainder == h, "cropped image")
    if b > depth:
        # The cutoff t^b P lies in tQ. Compute the two intersections
        # by subtracting dimensions of their reductions modulo t^k P.
        tq = [{(i, j + 1): x for (i, j), x in col.items() if j + 1 < b} for col in moved]
        def below(columns, k):
            return image_dimension([{ix: a for ix, a in col.items() if ix[1] < k}
                                    for col in columns], p)
        for k in range(-b, b + 1):
            actual = dim_q - below(moved, k) - image_dimension(tq, p) + below(tq, k)
            demand(actual == int(-depth >= k) + int(depth >= k), "A1 filtration", k)
    return image


def flags(a, b):
    # Split dual flags on the same basis. Compute all finite differences
    # of intersection dimensions, including the steps at zero.
    def overlap(i, j):
        return sum(u >= i and v >= j for u, v in zip(a, b))

    result = []
    for i, j in product(range(max(a) + 1), range(max(b) + 1)):
        count = overlap(i, j) - overlap(i + 1, j) - overlap(i, j + 1) + overlap(i + 1, j + 1)
        demand(count >= 0, "intersection multiplicity")
        result.extend([j - i] * count)
    demand(len(result) == len(a) and sum(result) == sum(b) - sum(a), "flag degree")
    return tuple(sorted(result))


def examples():
    f = FieldTable(5, 6)
    fixed_square(f)
    x = 5
    outputs = []
    # (A,B), Mason case, height, radical, forced length, weighted positions.
    cases = [
        (x**2, 1, ("sharp", 2, 3, 1), (-1, 1)),
        (x**3, 1, ("sharp", 3, 4, 2), (-2, 2)),
        (x**4 + 4*x**2 + 4, 1, ("sharp", 4, 5, 3), (-1, 1) * 3),
        (x**5, x + 1, ("strict", 5, 7, 4), (-5, 5)),
        (x**2 + 1, 1, ("strict", 2, 4, 0), (-1, 1)),
        (x**5 + x, 1, ("strict", 5, 10, 0), ()),
        (x**5, 1, ("inseparable", 5, 2, 8), ()),
    ]
    for a, b, expected, spectrum in cases:
        case = f.mason(a, b)
        demand(case == expected, "Mason example", case, expected)
        w = f.convolution(a, b, True)
        if not w:
            demand(case[1] >= case[2] and not spectrum, "Frobenius")
            continue
        demand(nilradical_test(f, a, b, w) == case[3], "nilradical and forced layers")
        factors = f.support[a] + f.support[b] + f.support[f.add(a, b)]
        positions = ()
        forced = excess = 0
        for q, d in sorted(f.support[w].items()):
            demand(f.order(w, q) == d, "Wronskian order")
            # In a DVR only the exponent matters here. The cleared leg
            # has a unit entry and determinant s^2, for s = W. Choose
            # the exact monomial if available and a unit model otherwise.
            unit = f.coeff[w][-1] if len(f.support[w]) == 1 else 1
            pair = pole(d, unit, 5)
            demand(pair == flags((d, d), (0, 2*d)), "split flags")
            for bound in (d, d + 2):
                length = comparison(d, unit, 5, bound)
                demand(length == pair[1], "image length")
            copies = f.degree[q]
            positions += pair * copies
            required = max(factors[q] - 1, 0)
            forced += required * copies
            excess += (length - required) * copies
        demand(positions == spectrum and forced == case[3] and forced + excess == f.degree[w],
               "single-object data", positions, case)
        slack = excess, case[2] - 1 - case[1] - excess
        demand(slack == [(0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (0, 4)][len(outputs)],
               "local and infinite slack", slack)
        full = positions + (0, 0) * sum(f.degree[g] for g in factors.keys() - f.support[w].keys())
        r, h2, _ = tensor(full)
        layers = sum(sum(2*j - 1 for j in range(1, n+1)) for n in positions if n > 0)
        demand(r == 2*sum(f.degree[g] for g in f.support[w])
               and 2*layers == h2 and 4*f.degree[w]**2 <= r*h2, "weighted layers")
        if not positions:
            demand(w == 1 and pole(0, 1, 5) == (0, 0) and comparison(0, 1, 5, 2) == 0,
                   "constant W")
            positions = (0, 0)
        outputs.append(positions)
    common = f.support[x**2] + f.support[x] + f.support[f.add(x**2, x)]
    demand(f.mason(x**2, x) is None and f.convolution(x**2, x, True) == x**2
           and sum(f.degree[g] for g in common) == 2, "common factor control")
    demand(area(*(edge(0, 0, 0, 2, v) for v in BASIS)) % 2 == 0, "bad spectral choice")
    # Over F2 the unchanged first leg has a unit inverse completion.
    demand(jumps(series(0)[0], 1, 1, 2) == (-1, 1), "binary leg")
    zero, same, split = (0, 0), (1, 1), (0, 2)
    demand([flags(u, v) for u, v in ((zero, same), (same, split), (split, zero))] ==
           [(1, 1), outputs[0], (-2, 0)], "three legs")
    return outputs


# One-drop tests on diagonal monomial faces. Each vector specifies
# exponents of one edge, in path order. Coordinates are independent.
def predicates(paths, recorded, scale):
    a, b, c, d = paths
    calibrated = tuple(sorted(a)) == recorded
    balanced_flat = all(sum(edge_exp) == 0 for edge_exp in paths) and all(
        i + j == k + l for i, j, k, l in zip(a, b, c, d))
    # On this family the form is scale times the ordinary matrix-unit
    # form. Both adjointness rules always hold, normalization iff scale=1.
    return calibrated, balanced_flat, scale == 1


def independence(pair):
    z = (0,)
    identity = (z, z, z, z)
    half = Fraction(1, 2)
    demand(predicates(identity, z, 1) == (True, True, True), "consistency")
    demand(predicates(identity, (half,), 1) == (False, True, True) and half**2 < 1, "A1")
    demand(predicates(((1,), z, z, z), (1,), 1) == (True, False, True), "A2")
    demand(predicates(((1,), (-1,), z, z), (1,), 1) == (True, False, True), "flat drift")
    demand(predicates(identity, z, -1) == (True, True, False), "A3")
    idle = (0, 0)
    reverse = tuple(-v for v in pair)
    face = (pair, reverse, idle, idle)
    false_pair = tuple(half * v for v in pair)
    demand(predicates(face, false_pair, 1) == (False, True, True)
           and sum(false_pair) == 0 and sum(v*v for v in false_pair) == half, "fractional grading")
    demand(predicates(face, pair, Fraction(1, 4)) == (True, True, False)
           and 0 < Fraction(sum(v*v for v in pair), 4) < 2, "weakened normalization")
    demand(predicates(face, pair, -1) == (True, True, False)
           and -sum(v*v for v in pair) == -2, "negative height")
    demand(predicates((pair, idle, idle, idle), pair, 1) == (True, False, True), "nonflat")
    demand(predicates((pair, idle, pair, idle), pair, 1) == (True, True, True)
           and min(pair) < 0, "flat composite can retain a pole")
    # r=0 for the actual H1 face. Its total volume is unchanged, but the
    # first path retains a simple pole in its second column at s=0.
    for s in (1, 2, 3, 4):
        a, b, c, d, lhs, rhs = zip(*(transport(s, v, shift=s) for v in BASIS))
        demand(all(area(*cols) == det for cols, det in zip((a, b, c, d), (1, 2, 2, 1)))
               and lhs != rhs and s*lhs[1][0] == 1, "r=0 control", lhs, rhs)


def dimension(rows):
    # Fraction-free elimination on sparse integer rows.
    basis = {}
    for row in rows:
        v = {i: x for i, x in row.items() if x}
        while v:
            key = min(v)
            if key not in basis:
                basis[key] = v
                break
            pivot = basis[key]
            v = {j: value for j in v.keys() | pivot.keys()
                 if (value := pivot[key]*v.get(j, 0) - v[key]*pivot.get(j, 0))}
    return len(basis)


def adjoints():
    # Solve for all 16 entries of an unknown bilinear form on M_2.
    # Enforce left and right transpose adjointness on matrix units.
    left, right = [], []
    for a, b, i, j, k, l in product(range(2), repeat=6):
        one, two = Counter(), Counter()
        one[a, j, k, l] += int(b == i)
        one[i, j, b, l] -= int(a == k)
        two[i, b, k, l] += int(j == a)
        two[i, j, k, a] -= int(l == b)
        for row in (one, two):
            demand(sum(n for (u, v, w, x), n in row.items() if (u, v) == (w, x)) == 0,
                   "matrix-unit metric")
        left.append(one)
        right.append(two)
    norm = [{(0, 0, 0, 0): 1}]
    demand([dimension(r) for r in (left, right, left + right, left + right + norm)]
           == [12, 12, 15, 16], "adjoint constraints")
    # A signed column metric preserves just the left rule. The row
    # version preserves just the right. Both have squared value -1 on E22.
    for slot, keep, lose in ((1, left, right), (0, right, left)):
        def evaluate(row):
            return sum(c * (-1)**index[slot] for index, c in row.items() if index[:2] == index[2:])
        demand(not any(map(evaluate, keep)) and any(map(evaluate, lose)), "one-sided pairing")


def tensor(data):
    # Rebuild the two-site tensor as a sum of simple arrays, then
    # flatten and contract. No rank is inferred from the Smith labels.
    n = len(data)
    terms = []
    for j, h in enumerate(data):
        e = tuple(int(i == j) for i in range(n))
        if h:
            terms.append((tuple(h*x for x in e), e))
    matrix = [[sum(a[i]*b[j] for a, b in terms) for j in range(n)] for i in range(n)]
    rank = dimension(dict(enumerate(row)) for row in matrix)
    gram = [[sum(x*y for x, y in zip(r, s)) for r in matrix] for s in matrix]
    h2 = sum(row[i] for i, row in enumerate(gram))
    h4 = sum(x*x for row in gram for x in row)
    demand(rank == len(terms) and h2 == sum(abs(v)**2 for v in data), "flattening")
    if rank:
        demand(rank >= Fraction(h2*h2, h4) and rank <= h2 <= rank*max(map(abs, data))**2,
               "height bounds", rank, h2, h4)
        demand((rank*h4 == h2*h2) == (len({abs(v) for v in data if v}) == 1),
               "sharpness")
    else:
        demand(h2 == h4 == 0, "zero branch")
    return rank, h2, h4


def flow(data):
    # Complex coordinates are ordered pairs of rationals. Project an
    # entire column into the two conjugate eigenspaces on each plane.
    signed, energy = [], Fraction(0)
    for i in range(0, len(data), 2):
        x, y = map(Fraction, data[i:i+2])
        if x == y == 0:
            continue
        demand(x == -y and y > 0, "positive frequency")
        projected = []
        for sign in (1, -1):
            omega = sign * y
            signed.append(omega)
            u, v = (x/2, sign*y/2), (y/2, -sign*x/2)
            demand(tuple(-y*q for q in v) == (-omega*u[1], omega*u[0])
                   and tuple(y*q for q in u) == (-omega*v[1], omega*v[0]), "eigenvector")
            mass = sum(q*q for q in (*u, *v))
            demand(mass == (x*x + y*y)/2, "branch mass")
            energy += mass
            projected.append((u, v))
        (u, v), (w, z) = projected
        demand(tuple(a+b for a, b in zip(u + v, w + z)) == (x, 0, y, 0), "resolution")
        demand(sum(a*b for a, b in zip(u + v, w + z)) == 0
               and area(u, w) + area(v, z) == 0, "Hermitian orthogonality")
        generator = ((0, -y), (y, 0))
        raw = sum(generator[j][k]*generator[k][j] for j, k in product(range(2), repeat=2))
        demand(raw == -2*y*y < 0, "trace without adjoint")
    demand(sum(signed) == 0 and sum(1 if w > 0 else -1 for w in signed) == 0, "crossings")
    demand(energy == tensor(data)[1], "branch energy")
    return energy / 2


def congruence(matrix, approximations):
    def rank(rows):
        return dimension(dict(enumerate(row)) for row in rows)

    r = rank(matrix)
    price = 1
    for p, a, low in approximations:
        demand(len(low) == len(matrix) and all(len(u) == len(v) and
               all((x-y) % (p**a) == 0 for x, y in zip(u, v)) for u, v in zip(matrix, low)),
               "bad congruence")
        price *= p ** (a * (r - rank(low)))
    # Direct signed expansion of every rank-size minor.
    volume = 0
    for rows in combinations(matrix, r):
        for cols in combinations(range(len(matrix[0])), r):
            minor = 0
            for perm in permutations(cols):
                term = 1
                for i, j in enumerate(perm):
                    term *= rows[i][j] * (-1)**sum(k > j for k in perm[:i])
                minor += term
            demand(minor % price == 0, "unpaid factor", minor, price)
            volume += minor**2
    energy = sum(x*x for row in matrix for x in row)
    demand(0 < price**2 * r**r <= volume * r**r <= energy**r, "minor bound")
    return price, energy


def extra_controls(data):
    # Parallel and independent linear readings have identical individual
    # ranks. Their joint ranks differ. These are maps, not ranks of sums.
    a, b = {0: 1}, {1: 1}
    demand((dimension([a]), dimension([b]), dimension([a, a]), dimension([a, b])) ==
           (1, 1, 1, 2), "joint readings")
    # Two complementary oblique idempotents on e_2. Their images add
    # to the input, yet the sum of squares is three instead of one.
    def project(v):
        return v[0] + v[1], 0

    def complement(v):
        return -v[1], v[1]

    for v in BASIS:
        p, q = project(v), complement(v)
        demand(project(p) == p and complement(q) == q and project(q) == complement(p) == (0, 0)
               and tuple(i+j for i, j in zip(p, q)) == v, "oblique resolution")
    demand(sum(x*x for x in p + q) == 3, "oblique energy")
    combined = data[0] + data[1]
    demand(tensor(combined) == (4, 10, 34) and flow(combined) == 5, "strict moment bound")
    demand(tensor((0, 0)) == (0, 0, 0), "no movement")
    z = ((0, 0), (0, 0))
    d = data[1]
    demand(congruence(((d[0], 0), (0, d[1])), [(2, 1, z)]) == (4, 8), "sharp")
    demand(congruence(((3, 4), (4, -3)), [(5, 2, ((3, 4), (54, 72)))]) == (25, 50),
           "rank-one approximation")
    demand(congruence(((2, 0), (0, 3), (0, 0)),
                      [(2, 1, ((0, 0), (0, 3), (0, 0))), (3, 1, ((2, 0), (0, 0), (0, 0)))])
           == (6, 13), "joint primes")
    demand(1 + 2**3 == 3**2 > 2 * 3 and Fraction(8*9, 2*3) == 12 > 8,
           "integer radical")


def moments(data):
    # Polynomial spectral projectors, including repeated and zero labels.
    support = sorted(set(data))
    masks = []
    for s in support:
        mask = []
        for x in data:
            value = Fraction(1)
            for t in support:
                if t != s:
                    value *= Fraction(x - t, s - t)
            mask.append(value)
        demand(mask == [int(x == s) for x in data], "spectral projector")
        masks.append(mask)
    demand(all(sum(column) == 1 for column in zip(*masks)), "spectral partition")
    monomials = [[sum(x**(i+j) for x in data) for j in range(3)] for i in range(3)]
    demand(dimension(dict(enumerate(row)) for row in monomials) == min(3, len(support)),
           "moment rank")
    for coeff in product(range(-2, 3), repeat=3):
        value = sum(coeff[i]*monomials[i][j]*coeff[j] for i, j in product(range(3), repeat=2))
        a, b, c = coeff
        squares = [sum(mask) * (a + b*s + c*s*s)**2 for mask, s in zip(masks, support)]
        demand(value == sum(squares) >= 0 and (value == 0) == (not any(squares)), "moment form")
    # Verify the three-slot witness via both contractions and flattening.
    active = [(i, (v, v*v)) for i, v in enumerate(data) if v]
    flat = [dict() for _ in data]
    for j, column in active:
        for k, component in enumerate(column):
            flat[j][j, k] = component
    demand(dimension(flat) == tensor(data)[0] == len(active), "three-slot witness")
    for j, row in enumerate(flat):
        demand([row.get((j, k), 0) for k in (0, 1)] == [data[j], data[j]**2], "slice")


def more_tests(data):
    for d in [*data, data[0] + data[1] + (0, 0), (-1, -1, 2)]:
        moments(d)
    demand(sum(i**3 for i in (-1, -1, 2)) == 6, "rank-three imbalance")
    demand(tensor((1, 2)) == (2, 5, 17) and 25 < 2 * 17, "strict lower bound")
    demand(16**2 * 2**2 > 8**2 and 2 % 4 != 0, "unavailable precision")
    for a, b in product(data[:3], repeat=2):
        kron = tuple(x*y for x, y in product(a, b))
        demand(tensor(kron) == tuple(x*y for x, y in zip(tensor(a), tensor(b))), "tensor product")
    for d in (1, 2, 5):
        # Apply the two skew projectors separately to both columns of D.
        block = ((-d, 0), (0, d))
        masses = []
        for sign in (1, -1):
            mass = 0
            for u, v in block:
                coords = (u, sign*v, v, -sign*u)
                mass += sum(Fraction(x, 2)**2 for x in coords)
            masses.append(mass)
        demand(masses == [d*d, d*d], "skew matrix projections")
        for s, u in product(range(-2, 3), repeat=2):
            demand(area((s, -u*d), (u*d, s)) == s*s + u*u*d*d, "characteristic polynomial")
    for v in BASIS:
        trial = transport(3, v)
        demand(trial[4] == trial[5] == (-v[0], 3*v[0] - 2*v[1]), "integer square")
    demand(transport(3, BASIS[1])[0][1] == Fraction(-1, 3), "integer pole")


def main():
    counts = sweep()
    faces, edges = check_face(), wave()
    data = examples()
    independence(data[0])
    adjoints()
    extra_controls(data)
    more_tests(data)
    records = [(tensor(d), flow(d)) for d in data]
    demand([entry for entry, _ in records] ==
           [(2, 2, 2), (2, 8, 32), (6, 6, 6), (2, 50, 1250), (2, 2, 2), (0, 0, 0)], "joint readout")
    print("Mason sweep", sum(n for _, n in counts), *[f"{key}={n}" for key, n in counts])
    print("H1 grid", faces, "dressed edges", edges, "filtration and pole controls PASS")
    print("A1 A2 A3 isolated drops PASS | adjoint constraints 12 12 15 16")
    print("F5 witnesses in order: square, cube, quadratic place, wild, off-support, constant W")
    for d, ((r, h2, h4), height) in zip(data, records):
        print(f"D={d} rank={r} H2={h2} H4={h4} height={height}")
    print("PASS | finite rank, congruences, skew branches, moments and radical lengths")


if __name__ == "__main__":
    main()
