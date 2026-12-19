"""Check the graph certificates independently using integer and rational arithmetic."""

import argparse
import hashlib
import json
from fractions import Fraction as F
from itertools import product
from math import comb, gcd, lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "data"
CASES = (
    ("K4", 4, 3), ("K6", 6, 5), ("Petersen", 10, 3),
    ("Paley5", 5, 2), ("Paley9", 9, 4), ("Paley13", 13, 6),
    ("Paley17", 17, 8), ("Paley29", 29, 14),
    ("Cyclic11", 11, 4), ("PSL5", 60, 15),
    ("Q3", 8, 3), ("Q4", 16, 4), ("Q5", 32, 5),
    ("Q6", 64, 6), ("Q7", 128, 7),
    ("Disjoint", 10, 4), ("Dumbbell", 12, 5),
    ("Random12", 12, 3), ("Random14", 14, 4),
    ("Circulant16", 16, 4), ("Circulant48", 48, 4), ("K4,4", 8, 4),
)
OBSTRUCTIONS = {"Q7", "Dumbbell", "Disjoint", "Circulant48"}
SHARP = {"K4", "K6", "Petersen", "Paley9", "Disjoint", "K4,4",
         "Q3", "Q4", "Q5", "Q6", "Q7"}


class Invalid(ValueError):
    """A proposed certificate failed a check."""


def check(ok, message):
    if not ok:
        raise Invalid(message)


def graph_shape(rows, n, d):
    check(len(rows) == n, "order")
    for i, row in enumerate(rows):
        check(len(row) == d and row == sorted(set(row)) and i not in row
              and 0 <= row[0] and row[-1] < n, "simple regular rows")
        check(all(i in rows[j] for j in row), "symmetry")


def random_edges(n, d):
    # Verify the first admissible configuration, including failed trials.
    last = {12: 21, 14: 54}[n]
    for t in range(last + 1):
        stubs = []
        for v in range(n):
            for slot in range(d):
                label = "%d/%d/%d/%d" % (n, d, t, v*d + slot)
                stubs.append((hashlib.sha256(label.encode()).hexdigest(), v))
        vertices = [v for _, v in sorted(stubs)]
        edges = {tuple(sorted(vertices[i:i+2])) for i in range(0, n*d, 2)}
        valid = len(edges) == n*d//2 and all(i < j for i, j in edges)
        check(valid == (t == last), "configuration trial")
    return edges


def identify(name, rows, n, d):
    if name == "PSL5":
        group = [(a, b, c, e) for a, b, c, e in product(range(5), repeat=4)
                 if (a*e - b*c) % 5 == 1 and 1 <= (a or b) <= 2]
        check(len(group) == n, "projective order")
    if name.startswith("Random"):
        edges = random_edges(n, d)

    def edge(i, j):
        # All queries have i < j.
        if name == "K4,4":
            return i < 4 <= j
        if name in ("K4", "K6"):
            return True
        if name == "Petersen":
            if i < 5 <= j:
                return j-i == 5
            return min(j-i, 5-j+i) == 1 + (i >= 5)
        if name == "Paley9":
            return i % 3 == j % 3 or i // 3 == j // 3
        if name.startswith("Paley"):
            return pow(j-i, (n-1)//2, n) == 1
        if name == "PSL5":
            a, b, c, e = group[i]
            x, y, z, w = group[j]
            return (e*x - b*z - c*y + a*w) % 5 == 0  # tr(g^-1 h)
        if name.startswith("Q"):
            return (i ^ j).bit_count() == 1
        if name == "Disjoint":
            return i // 5 == j // 5
        if name == "Dumbbell":
            if i < 6 <= j:
                return i < 2 and j == i + 6
            return j % 6 != 1
        if name.startswith("Random"):
            return (i, j) in edges
        distance = min(j-i, n-j+i)
        if name == "Cyclic11":
            return distance in (1, 3)
        check(name.startswith("Circulant"), "graph name")
        return distance <= 2

    for i in range(n):
        for j in range(i+1, n):
            check((j in rows[i]) == edge(i, j), "graph identity")


def parity(rows):
    """Return a balanced sign vector for a bipartite graph, or None."""
    signs = [0] * len(rows)
    connected = True
    bipartite = True
    for start, sign in enumerate(signs):
        if sign:
            continue
        if start:
            connected = False
        signs[start] = 1
        stack = [start]
        while stack:
            i = stack.pop()
            for j in rows[i]:
                if not signs[j]:
                    signs[j] = -signs[i]
                    stack.append(j)
                elif signs[j] == signs[i]:
                    bipartite = False
    return connected, signs if bipartite else None


def determinant(rows):
    """Coefficients of det(xI-A), descending, by bordering principal minors."""
    n = len(rows)
    coeff = [1]
    for i in reversed(range(n)):
        border = [j-i-1 for j in rows[i] if j > i]
        tail = [[j-i-1 for j in row if j > i] for row in rows[i+1:]]
        x = [int(j in border) for j in range(len(tail))]
        column = [1, 0]
        for k in range(len(tail)):
            column.append(-sum(x[j] for j in border))
            x = [sum(map(x.__getitem__, row)) for row in tail]
        coeff = [sum(a*b for a, b in zip(coeff, reversed(column[:k+1])))
                 for k in range(len(column))]
    return coeff


# The polynomial routines below use ascending coefficients.
def trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p


def primitive(p):
    """Remove positive content only. Sturm variations depend on signs."""
    if not p:
        return []
    scale = lcm(*(c.denominator for c in p))
    nums = [c.numerator * (scale // c.denominator) for c in p]
    divisor = gcd(*nums)
    return [a // divisor for a in nums]


def divide(p, q):
    r = list(p)
    quotient = [0] * max(0, len(p)-len(q)+1)
    while len(r) >= len(q):
        offset = len(r)-len(q)
        factor = F(r[-1], q[-1])
        quotient[offset] = factor
        for j, c in enumerate(q):
            r[j+offset] -= factor*c
        trim(r)
    return primitive(quotient), primitive(r)


def deflate(p, root):
    q, rem = divide(p, [-root, 1])
    check(not rem, "missing factor")
    return q


def multiply(a, b):
    out = [0] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def squared(p):
    # (-1)^deg(p) p(sqrt(x)) p(-sqrt(x)).
    even, odd = p[::2], p[1::2]
    out = multiply(even, even) + [0]
    for i, a in enumerate(multiply(odd, odd)):
        out[i+1] -= a
    return trim(out) if len(p) % 2 else [-x for x in trim(out)]


def sign(p, x):
    value, power = p[-1], 1
    for a in p[-2::-1]:
        power *= x.denominator
        value = value * x.numerator + power*a
    return (value > 0) - (value < 0)


def chain(p):
    seq = [p, primitive([i*a for i, a in enumerate(p) if i])]
    while len(seq[-1]) > 1:
        _, rem = divide(seq[-2], seq[-1])
        if not rem:
            break
        seq.append([-c for c in rem])
    return seq


def variations(signs):
    last, count = 0, 0
    for s in signs:
        if s:
            count += last*s < 0
            last = s
    return count


class Roots:
    """Exact comparison with the largest root of a real-rooted polynomial."""

    def __init__(self, p, lower, upper):
        check(len(p) >= 2 and p[-1] == 1, "monic polynomial")
        seq = chain(p)
        if len(seq[-1]) > 1:
            sf, r = divide(p, seq[-1])
            check(not r, "square-free division")
            seq = chain(sf)
        self.seq = seq
        check(len(seq[-1]) == 1, "Sturm gcd")
        self.infinity = variations(q[-1] for q in seq)
        at_lower = sign(seq[0], lower) == 0
        check(self.above(lower) + at_lower == len(seq[0])-1 and self.above(upper) == 0,
              "real root range")
        self.lo, self.hi = self.isolate(lower, upper)

    def above(self, x):
        return variations(sign(q, x) for q in self.seq) - self.infinity

    def compare(self, x):
        if self.above(x):
            return 1
        return 0 if sign(self.seq[0], x) == 0 else -1

    def isolate(self, lower, upper):
        # Integer polynomials here are monic. A rational root is integral.
        scale = 1 << 16
        a, b = lower*scale, upper*scale
        while a <= b:
            mid = (a+b)//2
            point = F(mid, scale)
            side = self.compare(point)
            if not side:
                return point, point
            if side > 0:
                a = mid+1
            else:
                b = mid-1
        lo, hi = F(b, scale), F(a, scale)
        check(self.above(lo) == 1 and self.above(hi) == 0, "isolating interval")
        return lo, hi

    def __str__(self):
        return str(self.lo) if self.lo == self.hi else f"({self.lo}, {self.hi})"


def known_spectrum(name, n, d, p):
    if name.startswith("Paley"):
        factors = [([-(n-1)//4, 1, 1], d)]
        check(7*n-25 > 0 and (7*n-25)**2 >= 4*n, "Paley bound")
    elif name.startswith("Q"):
        factors = [([2*i-d, 1], comb(d, i)) for i in range(1, d+1)]
    elif name == "Petersen":
        factors = [([-1, 1], 5), ([2, 1], 4)]
    elif name == "PSL5":
        factors = [([5, 1], 18), ([0, 1], 16), ([-3, 1], 25)]
    elif name in ("K4", "K6"):
        factors = [([1, 1], n-1)]
    else:
        return
    expected = [1]
    for factor, times in factors:
        for _ in range(times):
            expected = multiply(expected, factor)
    check(expected == p, "family spectrum")


def tree_returns(d, k):
    """Excursions with r returns, including the final return."""
    total = 0
    for r in range(1, k+1):
        paths, rem = divmod(r*comb(2*k-r, k), 2*k-r)
        check(rem == 0, "ballot division")
        total += paths * d**r * (d-1)**(k-r)
    return total


def tree_table(d, limit):
    # Radial dynamic program independent of the excursion formula.
    ways = [1] + [0]*limit
    answers = []
    for t in range(1, 2*limit+1):
        next_level = [0] * (limit+1)
        for depth, count in enumerate(ways):
            if depth:
                next_level[depth-1] += count
            if depth < limit:
                next_level[depth+1] += (d - bool(depth))*count
        ways = next_level
        if t % 2 == 0:
            k = t//2
            lower = comb(2*k, k)//(k+1) * (d-1)**k
            check(ways[0] == tree_returns(d, k) >= lower, "tree walk count")
            answers.append(ways[0])
    return answers


def walk_traces(rows, recorded, radius2, second, trivial, tree):
    n, d = len(rows), len(rows[0])
    check(len(recorded) == 8, "moment count")
    paths = [[int(i == j) for j in range(n)] for i in range(n)]
    traces = [n]
    for k, trace in enumerate(recorded, 1):
        old = paths
        paths = [apply(rows, row) for row in old]
        odd = sum(a*b for x, y in zip(old, paths) for a, b in zip(x, y))
        returns = [sum(v*v for v in x) for x in paths]
        check(odd >= 0 and sum(returns) == trace, "walk trace")
        traces.extend((odd, trace))
        check(min(returns) >= tree[k-1], "tree lower bound")
        # Use the lower endpoint of the isolator for a stronger test.
        check(trace - trivial*d**(2*k) <= (n-trivial)*radius2.lo**k,
              "residual moment")
        # Shift by d to control the second *largest* eigenvalue as well.
        binomial = [comb(2*k, i)*d**(2*k-i) for i in range(2*k+1)]
        shifted = sum(w*t for w, t in zip(binomial, traces, strict=True))
        floor = n*sum(w*t for w, t in zip(binomial[::2], [1]+tree[:k], strict=True))
        ceiling = (2*d)**(2*k) + (n-1)*(d+second.lo)**(2*k)
        check(floor <= shifted <= ceiling, "shifted moment")


def apply(rows, x):
    return [sum(map(x.__getitem__, neighbors)) for neighbors in rows]


def centered_certificate(rows, mixing2):
    """Check f(A²)(nI-J)=0 on the entire space for the square-free f."""
    n = len(rows)
    coeff = mixing2.seq[0]
    for i in range(n):
        basis = [-1]*n
        basis[i] += n
        value = [coeff[-1]*x for x in basis]
        for c in coeff[-2::-1]:
            value = apply(rows, apply(rows, value))
            value = [x+c*y for x, y in zip(value, basis)]
        check(not any(value), "centered annihilator")


def rayleigh(rows, vector, signs):
    d = len(rows[0])
    check(len(vector) == len(rows) and sum(vector) == 0, "Rayleigh centering")
    if signs:
        check(sum(s*x for s, x in zip(signs, vector)) == 0, "Rayleigh parity")
    norm = sum(x*x for x in vector)
    numerator = sum(x*y for x, y in zip(vector, apply(rows, vector)))
    check(numerator**2 > 4*(d-1)*norm**2, "Rayleigh obstruction")
    return F(numerator, norm)


def lazy_walk(rows, lazy, second, connected, signs):
    n, d = len(rows), len(rows[0])
    if signs:
        check(sum(signs) == 0 and apply(rows, signs) == [-d*x for x in signs],
              "period two")
    check((second.compare(d) < 0) == connected, "connectivity and contraction")
    check(len(lazy) == 7 and lazy[0] == [1] + [0]*(n-1), "lazy start")
    rate = (d + second.lo)/(2*d)
    initial = F(n-1, n)
    for t, state in enumerate(lazy):
        scale = (2*d)**t
        check(len(state) == n and min(state) >= 0 and sum(state) == scale,
              "lazy mass")
        if t:
            # Scatter mass outwards, including the weight d on each loop.
            target = [0]*n
            for i, mass in enumerate(lazy[t-1]):
                target[i] += d*mass
                for j in rows[i]:
                    target[j] += mass
            check(target == state, "lazy recurrence")
        norm = sum((F(x, scale) - F(1, n))**2 for x in state)
        check(norm <= initial * rate**(2*t), "lazy L2 decay")


def subset(side, n):
    check(side == sorted(set(side)) and 0 < len(side) < n
          and 0 <= side[0] and side[-1] < n, "proper subset")
    return sum(1 << i for i in side)


def discrepancy(pair, masks, n, d):
    check(len(pair) == 2, "pair length")
    s, t = map(len, pair)
    left, right = (subset(x, n) for x in pair)
    e = sum((row & right).bit_count() for i, row in enumerate(masks) if (left >> i) & 1)
    return F((n*e-d*s*t)**2, s*t*(n-s)*(n-t))


def envelope(name, obj, masks, n, d, mixing2):
    check(bool(obj["equal"]) == (name in SHARP), "equality coverage")
    check(bool(obj["fail"]) == (name in OBSTRUCTIONS), "failure coverage")
    if obj["equal"]:
        value = discrepancy(obj["equal"], masks, n, d)
        check(mixing2.compare(value) == 0, "sharp EML")
    if obj["fail"]:
        value = discrepancy(obj["fail"], masks, n, d)
        check(mixing2.compare(value) >= 0 and value > 4*(d-1), "EML obstruction")


def extremal_subsets(n, masks, d, mixing2, cut):
    """For fixed S and t, the t heaviest columns maximize e(S,T)."""
    if n <= 17:
        subsets = range(1, 1 << (n-1))
    else:
        # Additional direct tests alongside the all-pairs spectral proof.
        subsets = {cut, *masks, *(1 << i for i in range(n))}
        subsets.update((1 << i) | (1 << j) for i in range(n) for j in range(i))
    low_num, low_den = d, 1
    high_num, high_den = 0, 1
    products = [t*(n-t) for t in range(n)]
    for mask in subsets:
        s = mask.bit_count()
        loads = [(row & mask).bit_count() for row in masks]
        boundary = sum(x for i, x in enumerate(loads) if not ((mask >> i) & 1))
        size = min(s, n-s)
        if boundary*low_den < low_num*size:
            low_num, low_den = boundary, size
        loads.sort(reverse=True)
        deviation = 0
        for t in range(1, n):
            deviation += n*loads[t-1] - d*s
            square, denominator = deviation**2, products[s]*products[t]
            if square*high_den > high_num*denominator:
                high_num, high_den = square, denominator
    check(mixing2.compare(F(high_num, high_den)) >= 0, "extremal EML")
    return F(low_num, low_den*d), len(subsets)*(n-1)


def paley_minimum(masks, h):
    # A²=7I-A+7J fixes the sum of squares of the neighbor counts.
    for i, row in enumerate(masks):
        for j, col in enumerate(masks):
            check((row & col).bit_count() == 7*(i == j) + 7 - ((row >> j) & 1),
                  "Paley common neighbors")

    def least_squares(size, total):
        q, r = divmod(total, size)
        return size*q*q + r*(2*q+1)

    for s in range(1, 15):
        for internal in range(0, s*(s-1)+1, 2):
            boundary = 14*s-internal
            minimum = least_squares(s, internal) + least_squares(29-s, boundary)
            if minimum <= 7*s*(1+s) - internal:
                check(h <= F(boundary, 14*s), "Paley minimum")


def cycle_minimum(h):
    # The ±1 edges form one cycle, ±2 form the even and odd cycles.
    for even in range(25):
        for odd in range(25-even):
            size = even+odd
            if not size:
                continue
            first = 2*size if not (even and odd) else 2
            second = 2*((0 < even < 24) + (0 < odd < 24))
            check(h <= F(first+second, 4*size), "circulant minimum")


def cut_checks(rows, obj, second, mixing2):
    n, d = len(rows), len(rows[0])
    masks = [sum(1 << j for j in row) for row in rows]
    envelope(obj["name"], obj, masks, n, d, mixing2)
    side = obj["cut"]
    mask = subset(side, n)
    check(2*len(side) <= n, "cut size")
    boundary = sum((masks[i] & ~mask).bit_count() for i in side)
    h = F(boundary, d*len(side))
    minimum, extrema = extremal_subsets(n, masks, d, mixing2, mask)
    check(h == minimum, "minimum cut")
    lower = second.compare(d-2*d*h)
    check(lower >= 0, "Cheeger lower bound")
    check(second.compare(d-d*h*h/2) <= 0, "Buser upper bound")
    if n <= 17:
        method = "exhaustive"
    elif lower == 0:
        method = "gap equality"
    elif obj["name"] == "Paley29":
        paley_minimum(masks, h)
        method = "integer degrees"
    else:
        check(obj["name"] == "Circulant48", "cut proof")
        cycle_minimum(h)
        method = "cycles"
    return h, method, extrema


def validate_format(obj, name):
    check(type(obj) is dict and set(obj) == {
        "name", "adj", "char", "moments", "lazy", "cut", "ray", "equal", "fail"
    }, "schema")
    check(obj["name"] == name, "case order")
    for field, entries in obj.items():
        if field == "name":
            continue
        check(type(entries) is list, "array")
        vectors = entries if field in {"adj", "lazy", "equal", "fail"} else [entries]
        for vector in vectors:
            check(type(vector) is list and all(type(x) is int for x in vector),
                  "integer vector")


def verify_graph(spec, obj, trees):
    name, n, d = spec
    validate_format(obj, name)
    rows = obj["adj"]
    graph_shape(rows, n, d)
    identify(name, rows, n, d)
    connected, signs = parity(rows)
    check(connected == (name != "Disjoint"), "connectivity")
    check(bool(signs) == (name.startswith("Q") or name == "K4,4"), "bipartition")

    check(determinant(rows) == obj["char"], "characteristic polynomial")
    p = deflate(obj["char"][::-1], d)
    known_spectrum(name, n, d, p)
    second = Roots(p, -d, d)
    # Squaring the whole restricted spectrum includes -d in the mixing norm.
    mixing2 = Roots(squared(p), 0, d*d)
    if signs:
        check(mixing2.compare(d*d) == 0, "bipartite norm")
        radius2 = Roots(squared(deflate(p, -d)), 0, d*d)
    else:
        radius2 = mixing2
    bad = radius2.compare(4*(d-1)) > 0
    check(bad == (name in OBSTRUCTIONS) == bool(obj["ray"]), "Ramanujan verdict")
    witness = rayleigh(rows, obj["ray"], signs) if bad else None
    walk_traces(rows, obj["moments"], radius2, second, 1+bool(signs), trees[d])
    centered_certificate(rows, mixing2)
    lazy_walk(rows, obj["lazy"], second, connected, signs)
    h, method, extrema = cut_checks(rows, obj, second, mixing2)
    return second, radius2, mixing2, witness, h, method, extrema


def native_fields(obj):
    rows = obj["adj"]
    x = [i % 7 - 3 for i in range(len(rows))]
    quadratic = cut = 0
    ax = [0]*len(rows)
    for i, row in enumerate(rows):
        for j in row:
            ax[j] += x[i]
            quadratic += x[i]*x[j]
            cut += i % 3 == 0 and j % 2 == 0
    return [obj["moments"][1], quadratic, sum(a*a for a in ax), cut, obj["lazy"][4][0]]


def native_input(records, data):
    expected = [len(records)]
    for obj in records:
        rows = obj["adj"]
        expected.extend((len(rows), len(rows[0])))
        for row in rows:
            expected.extend(row)
        expected.extend(native_fields(obj))
    check(expected == data, "native cross-check")


def parse(content):
    lines = content.splitlines(keepends=True)
    check(len(lines) == len(CASES), "record count")
    records = []
    for line in lines:
        obj = json.loads(line)
        canonical = json.dumps(obj, sort_keys=True, separators=(",", ":")) + "\n"
        check(line == canonical.encode("ascii"), "noncanonical JSON")
        records.append(obj)
    return records


def mutations(records, trees, native):
    """Require specific semantic rejections without consulting file digests."""
    count = 0

    def reject(reason, fn, *args):
        nonlocal count
        try:
            fn(*args)
        except Invalid as error:
            if str(error) != reason:
                raise
            count += 1
        else:
            raise RuntimeError(f"mutation escaped detection ({reason})")

    cases = {spec[0]: (spec, obj) for spec, obj in zip(CASES, records, strict=True)}

    def corrupt(case, reason, **changes):
        spec, obj = cases[case]
        reject(reason, verify_graph, spec, obj | changes, trees)

    for spec, obj in cases.values():
        name, n, d = spec
        corrupt(name, "schema", extra=0)
        corrupt(name, "case order", **{"name": name+"?"})
        corrupt(name, "integer vector", moments=[False] + obj["moments"][1:])
        corrupt(name, "simple regular rows", adj=[[0]*d] + obj["adj"][1:])
        corrupt(name, "characteristic polynomial", char=obj["char"][:-1]+[obj["char"][-1]^1])
    small = cases["K4"][1]
    for k in range(8):
        trace = small["moments"].copy()
        trace[k] ^= 1
        corrupt("K4", "walk trace", moments=trace)
    for t in range(1, 7):
        lazy = [row.copy() for row in small["lazy"]]
        lazy[t][0] -= 1
        lazy[t][1] += 1
        corrupt("K4", "lazy recurrence", lazy=lazy)
    corrupt("K4", "lazy start", lazy=[[0, 1, 0, 0]]+small["lazy"][1:])
    corrupt("K4", "minimum cut", cut=[0])
    corrupt("K4", "proper subset", cut=[0, 0])
    corrupt("K4", "cut size", cut=[0, 1, 2])
    corrupt("K4", "sharp EML", equal=[[0], [1]])
    corrupt("K4", "equality coverage", equal=[])
    corrupt("K4", "Ramanujan verdict", ray=[1, 1, -1, -1])
    corrupt("Disjoint", "Rayleigh centering", ray=[1]*10)
    corrupt("Disjoint", "Rayleigh obstruction", ray=[1, -1]+[0]*8)
    corrupt("Disjoint", "failure coverage", fail=[])
    corrupt("Disjoint", "EML obstruction", fail=[[0], [5]])
    corrupt("Dumbbell", "Ramanujan verdict", ray=[])
    q3 = cases["Q3"][1]["adj"]
    _, signs = parity(q3)
    reject("Rayleigh parity", rayleigh, q3, signs, signs)
    reject("Paley minimum", paley_minimum,
           [sum(1 << i for i in row) for row in cases["Paley29"][1]["adj"]], F(45, 98))
    reject("circulant minimum", cycle_minimum, F(1, 15))
    reject("centered annihilator", centered_certificate, q3, Roots([-1, 1], 0, 9))
    reject("real root range", Roots, [1, 0, 1], -2, 2)
    reject("missing factor", deflate, [1, 1], 1)
    reject("record count", parse, b"")
    for i in [0, 3, -5, -4, -3, -2, -1]:
        forged = native.copy()
        forged[i] ^= 1
        reject("native cross-check", native_input, records, forged)
    return count


def polynomial_tests():
    """Exhaust root multisets, including ties and exact threshold hits."""
    from itertools import combinations_with_replacement
    count = 0
    for degree in range(1, 6):
        for roots in combinations_with_replacement(range(-3, 4), degree):
            p = q = [1]
            for a in roots:
                p = multiply(p, [-a, 1])
                q = multiply(q, [-a*a, 1])
            check(squared(p) == q, "square transform")
            test = Roots(p, -3, 3)
            check(test.lo == test.hi == max(roots), "integral largest root")
            for x in range(-3, 4):
                check(test.above(x) == sum(r > x for r in set(roots)), "Sturm endpoint")
            count += 1
    return count


def report(records, results):
    lines = [
        "# Verified spectra and minimum cuts", "",
        "Each open interval isolates one real algebraic root of the corresponding",
        "polynomial in the [graph records](data/graphs.jsonl) or its squared transform.",
        "The verifier compares thresholds by Sturm variations. The gap is d − λ₂.",
        "ρ² omits the bipartite sign mode. Λ² retains it for mixing.",
        "The final column gives the signed Rayleigh quotient of each obstruction.",
        "",
        "| Graph | n | d | λ₂ | ρ² | Λ² | 4(d−1) | h | Minimum proof | Obstruction |",
        "| --- | ---: | ---: | --- | --- | --- | ---: | ---: | --- | ---: |",
    ]
    for spec, result in zip(CASES, results, strict=True):
        name, n, d = spec
        second, radius, mixing, ray, h, method, _ = result
        lines.append(f"| {name} | {n} | {d} | {second} | {radius} | {mixing} "
                     f"| {4*(d-1)} | {h} | {method} | {ray if ray is not None else '—'} |")
    lines += ["", "## Mixing witnesses", "",
              "Each pair attains the displayed squared discrepancy after dividing by",
              "s t (n−s)(n−t). A failure exceeds 4(d−1) while respecting Λ².", "",
              "| Graph | Equality at Λ² | Failure value |", "| --- | ---: | ---: |"]
    for (name, n, d), obj in zip(CASES, records, strict=True):
        if obj["equal"] or obj["fail"]:
            masks = [sum(1 << j for j in row) for row in obj["adj"]]
            values = [str(discrepancy(obj[key], masks, n, d)) if obj[key] else "—"
                      for key in ("equal", "fail")]
            lines.append(f"| {name} | {values[0]} | {values[1]} |")
    return ("\n".join(lines)+"\n").encode("utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-report", action="store_true")
    args = parser.parse_args()
    records = parse((DATA/"graphs.jsonl").read_bytes())
    degrees = {d for _, _, d in CASES}
    trees = {d: tree_table(d, 64) for d in degrees}
    results = []
    for spec, obj in zip(CASES, records, strict=True):
        try:
            results.append(verify_graph(spec, obj, trees))
        except Invalid as error:
            raise Invalid(f"{spec[0]} failed {error}") from error
    native = list(map(int, (DATA/"kernels.txt").read_bytes().split()))
    native_input(records, native)
    trials = mutations(records, trees, native)
    polys = polynomial_tests()
    output = report(records, results)
    path = ROOT / "RESULTS.md"
    if args.write_report:
        path.write_bytes(output)
    else:
        check(path.read_bytes() == output, "stale results table")
    total = len(results)
    failures = len(OBSTRUCTIONS)
    print(f"graphs PASS n={total} Ramanujan={total-failures} obstructions={failures} "
          f"even_moments={8*total} shifted_moments={8*total} tree_counts={64*len(trees)}")
    print(f"mixing PASS all_pairs={total} extrema={sum(r[-1] for r in results)} "
          f"equalities={len(SHARP)} failures={failures}")
    print(f"cuts PASS minima={total} exhaustive={sum(r[5]=='exhaustive' for r in results)} "
          f"lazy_steps={6*total} bipartite={sum(parity(o['adj'])[1] is not None for o in records)}")
    print(f"tests PASS polynomial_cases={polys} graph_mutations={trials}")


if __name__ == "__main__":
    main()
