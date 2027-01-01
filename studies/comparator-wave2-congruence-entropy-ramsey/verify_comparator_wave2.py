#!/usr/bin/env python3
"""Exact finite checks accompanying the three mathematical proofs."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
from json import loads
from math import factorial, lcm, prod
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
REFS = ROOT / "refs" / "ComparatorChallenges"


def check(condition, label):
    if not condition:
        raise ValueError(label)


def sources():
    if not REFS.is_dir():
        print("SKIP sources (refs/ComparatorChallenges not present)")
        return
    pins = {
        "EuclideanRamseyNine": (26, 31, "nine_circle_configuration",
            "ab8ee7f671e70ade5db03334815dad6f6fc96010e2889b8be3b9fe2f81d99976"),
        "FiniteCongruenceGraph": (57, 59, "graph_criterion",
            "2ee495def2e1228bf13df520f6c66699ec22b2cd3bc1ae7383a30957aae9f967"),
        "GaussianFiniteEntropy": (184, 199, "finite_expected_regularization",
            "37eff76b72a2653affad98f7855e40a1bb1e518df2bf9b9ccdfd780e7b6e54b5"),
    }
    doc = (ROOT / "COMPARATOR_WAVE2_SOLVES.md").read_bytes()
    found = re.findall(rb"^(\w+)\.lean:(\d+)-(\d+)\n```lean\n(.*?)^```$",
                       doc, re.M | re.S)
    check(len(found) == len(pins), "citation count")
    for key, lo, hi, excerpt in found:
        name = key.decode("ascii")
        i, j, goal, digest = pins.pop(name)
        check((int(lo), int(hi)) == (i, j), "source interval")
        raw = (REFS / (name + ".lean")).read_bytes()
        check(sha256(raw).hexdigest() == digest, "source digest")
        check(excerpt == b"".join(raw.splitlines(True)[i-1:j]), "verbatim block")
        meta = loads((REFS / (name + ".json")).read_bytes())
        check([g.split(".")[-1] for g in meta["theorem_names"]] == [goal], "target")
        check(b"theorem " + goal.encode() + b" " in excerpt and
              excerpt.endswith(b"  sorry\n"), "theorem boundary")
    check(not pins, "missing source")
    print("PASS sources 3 hashes, goal names and complete verbatim statements")


def log_box(x):
    """Rational lower and upper bounds for log x, x >= 1."""
    check(x >= 1, "series domain")
    y = (F(x) - 1) / (x + 1)
    low = sum(2 * y**i / i for i in range(1, 25, 2))
    return low, low + 2 * y**25 / (25 * (1-y*y))


def constants():
    lo, hi = log_box(2)
    el = sum(F(1, factorial(j)) for j in range(9))
    eu = el + F(10, 9 * factorial(9))
    check(F(693, 1000) < lo < hi < F(694, 1000), "log 2")
    check(F(367, 1000) < 1/eu < 1/el < F(368, 1000), "inverse e")
    check(hi < 2/eu and F(17, 32)*lo > 1/el, "boundary margin")
    check(log_box(F(10, 3))[1] < F(121, 100), "small residual")
    low_a = F(7, 20)
    check(low_a**2 < F(1, 8) < F(9, 25)**2, "three-dimensional threshold")
    b = F(3, 4)*lo
    check(3*low_a > 1 and 1-2*low_a <= F(3, 10) < 1/eu, "first-level counts")
    check(2*b*low_a > F(3, 10)*F(121, 100), "two first-level cells")
    check(b*(low_a + F(4, 8)) > 1/el, "two second-level cells")
    check(3*hi < 4 and (3*b-lo)/2-b/8 == F(17, 32)*lo, "one second-level cell")
    # A bound using only h>=1 loses the n=3 margin as q tends to 1/2.
    check(3*hi/4 < lo, "coarse n=3 estimate must fail")
    return lo, hi, 1/el


def add_log(table, weight, x):
    """Accumulate weight * log(x) in the basis log(prime)."""
    check(x > 0, "positive logarithm")
    for value, sign in [(x.numerator, 1), (x.denominator, -1)]:
        p = 2
        while p*p <= value:
            while value % p == 0:
                table[p] += weight*sign
                value //= p
            p += 1
        if value > 1:
            table[value] += weight*sign


def balance_nonnegative(coeff):
    m = lcm(*(v.denominator for v in coeff.values()))
    return prod(F(p)**int(m*v) for p, v in coeff.items()) >= 1


def exact_tree(n, atoms, inclusive=False, strict_stop=False):
    # A path is a tuple of child numbers. Inputs are uniform on disjoint cells.
    check(sum(atoms.values()) == 1 and min(atoms.values()) > 0, "probability")
    check(all(0 <= i < 2**n for path in atoms for i in path), "address")
    check(all(path[:j] not in atoms for path in atoms for j in range(len(path))),
          "prefix disjointness")
    leaves = {}
    live = [((), atoms, ())]
    while live:
        cell, event, history = live.pop()
        total = sum(event.values())
        law = {k: F(v)/total for k, v in event.items()}
        masses = Counter()
        for k, t in law.items():
            check(k[:len(cell)] == cell, "descendant")
            for j in range(len(cell)+1, len(k)+1):
                masses[k[:j]] += t
        chosen = []
        for k in sorted(masses, key=lambda s: (len(s), s)):
            test = masses[k]**2 * 2**(n*(len(k)-len(cell)))
            if test > 1 or (inclusive and test == 1):
                if all(k[:len(c)] != c for c in chosen):
                    chosen.append(k)
        # Under each unselected uniform atom the ratio to the threshold decreases.
        branches = {c: {} for c in chosen + [None]}
        for k, t in event.items():
            labels = [c for c in chosen if k[:len(c)] == c]
            check(len(labels) <= 1, "overlapping first-heavy cells")
            branches[labels[0] if labels else None][k] = t
        identity, drift = Counter(), Counter()
        for k, t in law.items():
            add_log(identity, t, t * 2**(n*(len(k)-len(cell))))
        progress = F(0)
        for label, group in branches.items():
            if not group:
                continue
            mass = sum(group.values())
            t = F(mass)/total
            target = cell if label is None else label
            inc = len(target)-len(cell)
            stop = label is None and (2*t > 1 if strict_stop else 2*t >= 1)
            progress += t*(inc+int(stop))
            add_log(identity, -t, t*2**(n*inc))
            add_log(drift, t, t)
            drift[2] += t*(F(3*n*inc, 4) + int(stop))
            for k in group:
                add_log(identity, -law[k], law[k]/t * 2**(n*(len(k)-len(target))))
            path = history+(label,)
            if stop:
                for c in masses:
                    prob = sum((law[k] for k in group if k[:len(c)] == c), F(0))/t
                    check(prob**2 * 2**(n*(len(c)-len(cell))) <= 4, "terminal regularity")
                check(path not in leaves, "unique log")
                leaves[path] = (mass, len(cell))
            else:
                check(inc or mass < total, "retry must shrink")
                live.append((target, group, path))
        check(not any(identity.values()), "conditional KL identity")
        if not (inclusive or strict_stop):
            check(progress >= F(1, 2) and balance_nonnegative(drift), "live budget")
    check(sum(m for m, _ in leaves.values()) == 1, "termination")
    attempts = sum(len(path)*v[0] for path, v in leaves.items())
    depth = sum(m*h for m, h in leaves.values())
    check(attempts <= 2*(1+depth), "expected attempts")
    return leaves, attempts, depth


def trees():
    def fixture(first, count):
        return {first: 1-F(count, 16), **{(k,): F(1, 16) for k in range(1, count+1)}}
    retry, half = fixture((0,), 4), fixture((0, 0), 8)
    jump = {(k, 0): F(1, 16) for k in range(16)}
    check(exact_tree(8, {(): F(1)})[1:] == (1, 0), "uniform root")
    rt = exact_tree(8, retry)
    check(rt[1:] == (F(9, 4), 1) and
          rt[0][(None, (1,), None)] == (F(1, 16), 1), "retry")
    hf = exact_tree(8, half)
    check(hf[1:] == (2, 1) and hf[0][(None,)] == (F(1, 2), 0)
          and ((0,), (0, 0), None) in hf[0], "half-stop and first heavy")
    check(exact_tree(8, half, strict_stop=True) != hf, "strict stop mutant")
    check(exact_tree(8, jump)[1:] == (2, 2), "two-level jump")
    check(exact_tree(8, jump, inclusive=True)[1:] == (3, 2), "inclusive heavy mutant")
    check(F(1, 16)/F(1, 4) > F(2, 16), "premature retry stop violates regularity")
    check(F(1, 16)/F(1, 2) == F(2, 16), "regularity equality")
    check(((0, 0), None) not in hf[0], "skipping first heavy")
    check(exact_tree(8, fixture((0,), 1))[1:] == (F(33, 16), 1), "thin residual")
    for case in [
            {(0, 0): F(1, 4), (1, 0): F(1, 4), (2, 0): F(1, 4), (3,): F(1, 4)},
            {(0,): F(3, 8), (1,): F(3, 8), (2,): F(1, 4)},
            {(0,): F(3, 8), (1, 0): F(3, 16), (2, 0): F(3, 16), (3,): F(1, 4)},
            {(0,): F(3, 8), (1, 0): F(3, 16), (2,): F(1, 4), (3,): F(3, 16)}]:
        exact_tree(3, case)


def obstruction():
    lo, hi, inv_e = constants()
    r, s, u = F(33, 64), F(31, 64), F(3, 5)
    w = (r, s*r, s*s*u, s*s*(1-u))
    check(sum(w) == 1 and max(w) == r, "product law")
    for index in range(4):
        tail = w[index:]
        check(tail[0]/sum(tail) > F(1, 2), "retry heavy")
        for other in tail[1:]:
            check(other/sum(tail) <= F(2, 5), "unselected child bound")
            for h in range(1, 7):
                check(other/sum(tail)*r**(h-1) <= F(1, 2**h), "hidden descendant")
    check(s*r*r > F(1, 8) and s*r <= F(1, 4), "old split hides heavy grandchild")
    for x, k in [(1/r, 662), (1/s, 724), (1/u, 510), (1/(1-u), 916)]:
        check(log_box(x)[0] > F(k, 1000), "entropy lower log")
    lower = ((1+s)*(r*662+s*724) + s*s*(u*510+(1-u)*916))/1000
    check(6*(2*hi-lower) < F(5, 4) < F(4, 3) < 3*lo-2*inv_e, "strict KL violation")
    # Enumerate the terminal paths determined by the checked first-heavy rule.
    total = length = F(0)
    entropy = Counter()
    count = 0
    for address in product(range(4), repeat=6):
        mass = prod(w[i] for i in address)
        total += mass
        length += mass*(7+sum(address))
        add_log(entropy, -mass, mass)
        count += 1
    for x, weight in [(r, 1+s), (u, s*s)]:
        for y in (x, 1-x):
            add_log(entropy, 6*weight*y, y)
    check(count == 4096 and total == 1 and not any(entropy.values()), "entropy factorization")
    check(length == F(121621, 10240), "dimension two expected attempts")
    trees()
    print("PASS entropy n0=3 bounds, exact conditional trees and controls")
    print("PASS n=2 obstruction 4096 leaves, depth 6, mean attempts", length)



def circle(t):
    a = F(1-t*t, 1+t*t)
    b = F(2*t, 1+t*t)
    check(a*a+b*b == 1 and b/(1+a) == t, "unit circle and recoverability")
    return a, b


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def linear_system(matrix, target):
    """Return determinant and solution by exact elimination on the rows."""
    n = len(target)
    table = [list(map(F, row)) + [F(t)] for row, t in zip(matrix, target, strict=True)]
    determinant = F(1)
    for i in range(n):
        k = next((j for j in range(i, n) if table[j][i]), None)
        if k is None:
            return 0, None
        if k != i:
            table[i], table[k] = table[k], table[i]
            determinant = -determinant
        pivot = table[i][i]
        determinant *= pivot
        table[i] = [x/pivot for x in table[i]]
        for j in range(n):
            if i != j:
                table[j] = [x-table[j][i]*y for x, y in zip(table[j], table[i])]
    return determinant, [row[-1] for row in table]


def nine():
    def evaluations(last):
        for j, d in enumerate([0]*5+[1]*3+[last]):
            a, b = circle(j)
            yield (1, a, b, a*a, a*b, d*a, d*b, d, d*d)
    rows = tuple(evaluations(2))
    target = [0]*8+[F(1, 2)]
    det, c = linear_system(list(zip(*rows)), target)
    check(det == F(4608, 2172015625), "nine-point determinant")
    check([dot(c, col) for col in zip(*rows)] == target, "weights")
    check(linear_system(list(zip(*evaluations(1))), target)[0] == 0, "merged speeds")
    # Substitute first derivatives of an orthonormal pair e_1,e_2.
    values = []
    X, U, V = (3, -4, 1, 2), (0, 2, 3, 4), (-2, 0, 5, -2)
    for _, a, b, _, _, da, db, d, _ in rows:
        base = [x+a*u+b*v for x, u, v in zip(X, U, V)]
        full = [x+y for x, y in zip(base, [-db, da, 0, 0])]
        values.append(dot(full, full))
        check(values[-1] == dot(base, base)+2*d*(-b*X[0]+a*X[1]+U[1])+d*d,
              "moving frame cross term")
    check(dot(values, c) == F(1, 2), "real obstruction")
    print("PASS real interpolation determinant", det, "and singular speed control")


# Pairs of rationals, with bilinear multiplication.
ONE = (F(1), F(0))
ZERO = (F(0), F(0))


def mul(x, y):
    a, b = x
    u, v = y
    return a*u-b*v, a*v+b*u


def power(z, m):
    ans = ONE
    for _ in range(m):
        ans = mul(ans, z)
    return ans


def ratio(z, w):
    a, b = w
    d = a*a+b*b
    return mul(z, (a/d, -b/d))


def sumz(values):
    x = y = F(0)
    for a, b in values:
        x += a
        y += b
    return x, y


def denominators(points):
    result = []
    for i, (a, b) in enumerate(points):
        v = ONE
        for j, (u, w) in enumerate(points):
            if i != j:
                v = mul(v, (a-u, b-w))
        result.append(v)
    return result


def seven():
    z = [circle(i) for i in range(7)]
    den = denominators(z)
    check(ZERO not in den and ZERO in denominators(z[:-1]+z[:1]), "repeated node")
    w = [ratio(power(t, 2), d) for t, d in zip(z, den)]
    moments = [sumz(ratio(power(t, k), d) for t, d in zip(z, den)) for k in range(7)]
    check(moments == [ZERO]*6+[ONE] and sumz(w) == ZERO, "interpolation moments")
    check(moments[4] == ZERO, "missing shift kills the stationary frame")
    for X, U, V in [((0,)*4, (0,)*4, (0,)*4),
                    ((3, -4, 1, 2), (0, 2, 3, 4), (-2, 0, 5, -2))]:
        square, hermitian = [], []
        for a, b in z:
            d = power((a, b), 2)
            jet = [sumz([(x+a*u+b*v, 0), mul((c, 0), d)])
                   for x, u, v, c in zip(X, U, V, [-b, a, 0, 0])]
            square.append(sumz(mul(q, q) for q in jet))
            hermitian.append((sum(x*x+y*y for x, y in jet), 0))
        check(sumz(mul(x, y) for x, y in zip(w, square)) == ONE, "seven-point sum")
        if not any(X):
            check(sumz(mul(x, y) for x, y in zip(w, hermitian)) == ZERO, "Hermitian mutant")
    print("PASS Gaussian rational seven-point obstruction and three mutants")


def bins():
    # Rows indexed by hypothetical points. Columns are the coloring functions.
    for m, B in ((7, 16), (9, 20)):
        check(B > 2*m and B**m >= 2, "dimension-free bin count")
        rows = [[F(1, m) - int(j == 0) + (F(1, 2*m) if i == j else -F(1, 2*m*(m-1)))
                 for j in range(m)] for i in range(m)]
        check(all(sum(row) == 0 for row in rows), "zero sums")
        check(sum(row[i] for i, row in enumerate(rows)) == F(1, 2), "diagonal sum")

        def colors(base):
            return {sum((base*(v % 1) // 1)*base**j for j, v in enumerate(row))
                    for row in rows}

        check(len(colors(B)) > 1 and len(colors(m//2)) == 1, "coarse-bin control")
    print("PASS bin separations and coarse monochromatic controls")


class Carrier:
    """Symmetric reflexive relations as masks of the unordered distinct pairs."""

    def __init__(self, n):
        self.n = n
        self.points = range(n)
        self.pairs = list(combinations(self.points, 2))
        self.bits = {(i, i): 0 for i in self.points}
        for k, (i, j) in enumerate(self.pairs):
            self.bits[i, j] = self.bits[j, i] = 1 << k
        self.top = (1 << len(self.pairs))-1
        self.masks = range(1+self.top)
        self.rels = tuple(s for s in self.masks if self.closure(s) == s)
        self.maps = tuple(product(self.points, repeat=n))
        self.preserves = {g: frozenset(s for s in self.rels if self.image(g, s) & ~s == 0)
                          for g in self.maps}

    def closure(self, s):
        # Transitive closure by allowing one additional intermediate vertex.
        for k in self.points:
            for i, j in self.pairs:
                if not (self.bits[i, k] | self.bits[k, j]) & ~s:
                    s |= self.bits[i, j]
        return s

    def image(self, g, s):
        out = 0
        for k, (i, j) in enumerate(self.pairs):
            if s & (1 << k):
                out |= self.bits[g[i], g[j]]
        return out

    def binary_congruences(self, op):
        # Compare a direct quotient table with all one-variable slices.
        n = self.n
        congruences = set(self.rels)
        for i in self.points:
            congruences.intersection_update(self.preserves[op[n*i:n*i+n]],
                                             self.preserves[op[i::n]])
        direct = set()
        for rel in self.rels:
            reps = [next(j for j in self.points if not self.bits[i, j] & ~rel)
                    for i in self.points]
            if all(reps[op[i*n+j]] == reps[op[reps[i]*n+reps[j]]]
                   for i, j in product(self.points, repeat=2)):
                direct.add(rel)
        check(direct == congruences, "binary compatibility versus translations")
        return frozenset(direct)

    def witness(self, family, expected=True):
        check({0, self.top} <= family <= set(self.rels), "threshold equivalences")
        check(all(x & y in family for x in family for y in family), "intersection")
        # Meet of all thresholds above a mask. Includes the diagonal-only seed case.
        def generated(mask):
            ans = self.top
            for rel in family:
                if not mask & ~rel:
                    ans &= rel
            return ans
        colors = {p: generated(bit) for p, bit in self.bits.items()}
        for p, color in colors.items():
            check(color == colors[p[::-1]] and (color == 0) == (p[0] == p[1]), "metric")
        for i, j, k in product(self.points, repeat=3):
            check(not colors[i, k] & ~generated(colors[i, j] | colors[j, k]), "triangle")
        for level in family:
            threshold = sum(self.bits[p] for p in self.pairs if not colors[p] & ~level)
            check(threshold == level, "threshold recovery and order reflection")
        good = [g for g in self.maps if all(
            not colors[g[i], g[j]] & ~colors[i, j] for i, j in self.pairs)]
        check(set(good) == {g for g in self.maps if family <= self.preserves[g]},
              "admissible maps")
        recovered = set(self.rels)
        for g in good:
            recovered.intersection_update(self.preserves[g])
        missing = set()
        for mask in self.masks:
            marked = 0
            for g in good:
                marked |= self.image(g, mask)
            check(marked & mask == mask, "identity")
            connected = self.closure(marked)
            check(connected in recovered, "maps preserve generated paths")
            check(not connected & ~generated(mask), "monotone colors")
            if connected != generated(mask):
                missing.add(mask)
        check((recovered == family) == (not missing) == expected, "graph criterion")
        return missing


def graphs():
    one, three, four = (Carrier(n) for n in (1, 3, 4))
    one.witness({0})
    check(len(three.rels) == 5 and len(four.rels) == 15, "partition counts")
    # No operations, and adjoining arbitrary nullary symbols, give the same family.
    check(all(len({constant for _ in product(three.points, repeat=0)}) == 1
              for constant in three.points), "empty tuple")
    families = Counter(three.binary_congruences(op) for op in product(three.points, repeat=9))
    check(sum(families.values()) == 19683, "binary enumeration")
    check(frozenset((0, 1, 4, 7)) in families and frozenset(three.rels) in families,
          "Boolean and diamond fixtures")
    for family in families:
        three.witness(family)
    unary = Counter(four.preserves.values())
    check(sum(unary.values()) == 256, "unary enumeration")
    for family in unary:
        four.witness(family)
    # In B2 on four vertices, the top join of 01 and 23 is disconnected.
    failed = four.witness({0, 1, 32, 63}, expected=False)
    check(33 in failed, "disjoint atom control")
    restricted = [(0, 1, 2)] + [(x,)*3 for x in three.points]
    marked = 0
    for g in restricted:
        marked |= three.image(g, 1)
    check(three.closure(marked) == 1 and three.top == 7, "insufficient placements")
    three.witness({0, 7})
    check(three.closure(5) == 7 and 5 != 7, "transitive closure control")
    print("PASS graphs 19683 binary tables and 256 unary maps,",
          len(families), "and", len(unary), "families, connectivity controls")


def main():
    sources()
    obstruction()
    nine()
    seven()
    bins()
    graphs()
    print("PASS all primary exact checks")


if __name__ == "__main__":
    main()
