#!/usr/bin/env python3
"""Independent verifier for the finite group certificates.

It uses the Python standard library and exact integers only. It does four things.

1. It checks every stored certificate with a second implementation of the Lean checker and compares
   the exact fault code with the code that the Lean kernel confirmed.
2. It rebuilds the random mutants from a fixed seed and compares them with the stored ones.
3. It recomputes what each accepted certificate states with a different method (all subgroups of a
   group, orbits by search, colourings one by one, conjugates of a Sylow subgroup).
4. It tests the main theorems on concrete groups and rejects tampered packages.

Run `verify_independent.py --write` to rebuild the stored data. Without arguments nothing is written.
"""

import json
import sys
from itertools import permutations, product
from math import factorial, gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIBRARY = "FiniteGroupsSylow"
MAX_SIZE = 32
MAX_ORDER = 700
MUTANT_COUNT = 1200
SEED = 20261228
PARTS = 12

FAULTS = {
    1: "unknownKind", 2: "badArity", 3: "badShape", 4: "outOfRange", 5: "duplicateEntry",
    10: "identityFails", 11: "inverseFails", 12: "notAssociative", 13: "abelianMismatch",
    20: "identityMissing", 21: "notClosed", 22: "indexMismatch", 23: "notTransversal",
    30: "notHomomorphism", 31: "notSurjective", 32: "kernelMismatch",
    40: "actionIdentityFails", 41: "actionProductFails", 42: "notOrbitTransversal",
    43: "fixedSumMismatch",
    50: "cycleCountMismatch", 51: "colouringCountMismatch",
    60: "notPrime", 61: "notFullPower", 62: "orderMismatch", 63: "notConjugate",
    64: "normalizerMismatch", 65: "sylowCountMismatch",
    70: "notNormal", 71: "trivialSubgroup",
    80: "notPrimePower", 81: "factorizationMismatch", 82: "candidateSurvives", 83: "powerIsOne",
    90: "labelNotInvariant", 91: "notConjugateToRep", 92: "classSizeMismatch",
    93: "representativeMismatch",
    100: "classSumMismatch", 101: "divisorSumExists",
    110: "notHalf", 111: "notSquare", 112: "tooFewSquares",
    120: "spectrumMismatch", 121: "spectraEqual",
    130: "towerBaseFails", 131: "levelNotClosed", 132: "commutatorTooHigh",
}
CODE = {name: code for code, name in FAULTS.items()}


class Fault(Exception):
    """A refused certificate."""


def need(cond, message):
    """Stop the whole verification when a fact does not hold."""
    if not cond:
        raise ValueError(message)


def ensure(cond, name):
    """Refuse the certificate with the given fault when a test fails."""
    if not cond:
        raise Fault(name)


# ---------------------------------------------------------------------------
# The checker, written a second time
# ---------------------------------------------------------------------------

def rows(table, count, width):
    """Cut a flat table into rows."""
    return [table[start * width:(start + 1) * width] for start in range(count)]


def below(bound, *lists):
    return all(value < bound for values in lists for value in values)


def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, p))


def group_rows(n, e, table, inverse):
    """Test the group axioms and return the rows of the table."""
    mul = rows(table, n, n)
    ensure(mul[e] == list(range(n)), "identityFails")
    ensure(all(mul[inverse[a]][a] == e for a in range(n)), "inverseFails")
    for a, b in product(range(n), repeat=2):
        left = mul[mul[a][b]]
        ensure(left == [mul[a][c] for c in mul[b]], "notAssociative")
    return mul


def subgroup_set(mul, e, members):
    """Test that the listed elements form a subgroup and return them as a set."""
    found = set(members)
    ensure(len(found) == len(members), "duplicateEntry")
    ensure(e in found, "identityMissing")
    ensure({mul[a][b] for a in found for b in found} <= found, "notClosed")
    return found


def check_group(h, t, v):
    n, e, flag = h
    ensure(len(t) == n * n and len(v) == n, "badShape")
    ensure(e < n and flag < 2 and below(n, t, v), "outOfRange")
    mul = group_rows(n, e, t, v)
    ensure((mul == [list(column) for column in zip(*mul)]) == (flag == 1), "abelianMismatch")


def check_lagrange(h, t, v, s, r):
    n, e, k = h
    ensure(len(t) == n * n and len(v) == n, "badShape")
    ensure(e < n and below(n, t, v, s, r), "outOfRange")
    mul = group_rows(n, e, t, v)
    sub = subgroup_set(mul, e, s)
    ensure(len(r) == k, "indexMismatch")
    covered = sorted(mul[a][x] for a in r for x in sub)
    ensure(covered == list(range(n)), "notTransversal")


def check_quotient(h, t, v, q, w, f, s):
    n, e, m, d = h
    ensure(len(t) == n * n and len(v) == n and len(q) == m * m and len(w) == m and len(f) == n,
           "badShape")
    ensure(e < n and d < m and below(n, t, v, s) and below(m, q, w, f), "outOfRange")
    mul = group_rows(n, e, t, v)
    other = group_rows(m, d, q, w)
    ensure(all(f[mul[a][b]] == other[f[a]][f[b]] for a, b in product(range(n), repeat=2)),
           "notHomomorphism")
    ensure(set(f) == set(range(m)), "notSurjective")
    ensure(set(s) == {a for a in range(n) if f[a] == d}, "kernelMismatch")


def check_burnside(h, t, v, a, r):
    n, e, m, k, s = h
    ensure(len(t) == n * n and len(v) == n and len(a) == n * m, "badShape")
    ensure(e < n and below(n, t, v) and below(m, a, r), "outOfRange")
    mul = group_rows(n, e, t, v)
    move = rows(a, n, m)
    ensure(move[e] == list(range(m)), "actionIdentityFails")
    ensure(all(move[mul[g][x]] == [move[g][y] for y in move[x]]
               for g, x in product(range(n), repeat=2)), "actionProductFails")
    ensure(len(r) == k, "indexMismatch")
    reached = sorted(point for start in r for point in {image[start] for image in move})
    ensure(reached == list(range(m)), "notOrbitTransversal")
    ensure(sum(image[x] == x for image in move for x in range(m)) == s, "fixedSumMismatch")


def cycle_lengths_count(images):
    """The number of cycles of a permutation given by its list of images."""
    seen = set()
    count = 0
    for start in range(len(images)):
        if start not in seen:
            count += 1
            point = start
            while point not in seen:
                seen.add(point)
                point = images[point]
    return count


def cycle_list(n, d):
    """Cycle counts of all rotations and, for d = 1, of all reflections, by following the cycles."""
    found = [cycle_lengths_count([(x + a) % n for x in range(n)]) for a in range(n)]
    if d == 1:
        found += [cycle_lengths_count([(a - x) % n for x in range(n)]) for a in range(n)]
    return found


def check_necklace(h, c):
    n, k, d, s = h
    ensure(0 < n <= MAX_SIZE and k <= MAX_SIZE and d < 2, "outOfRange")
    ensure(c == cycle_list(n, d), "cycleCountMismatch")
    ensure(sum(k ** count for count in c) == s * len(c), "colouringCountMismatch")


def check_sylow(h, t, v, first, second, z):
    n, e, p, a, m, s, g = h
    ensure(len(t) == n * n and len(v) == n, "badShape")
    ensure(e < n and g < n and p <= MAX_SIZE and a <= MAX_SIZE and below(n, t, v, first, second, z),
           "outOfRange")
    mul = group_rows(n, e, t, v)
    ensure(is_prime(p), "notPrime")
    ensure(n == p ** a * m and m % p != 0, "notFullPower")
    one = subgroup_set(mul, e, first)
    two = subgroup_set(mul, e, second)
    ensure(len(one) == len(two) == p ** a, "orderMismatch")
    ensure({mul[mul[g][x]][v[g]] for x in one} <= two, "notConjugate")
    ensure(len(set(z)) == len(z), "duplicateEntry")
    normal = {x for x in range(n) if {mul[mul[x][y]][v[x]] for y in one} <= one}
    ensure(set(z) == normal, "normalizerMismatch")
    ensure(s * len(z) == n, "sylowCountMismatch")


def check_normal(h, t, v, s):
    n, e = h
    ensure(len(t) == n * n and len(v) == n, "badShape")
    ensure(e < n and below(n, t, v, s), "outOfRange")
    mul = group_rows(n, e, t, v)
    sub = subgroup_set(mul, e, s)
    ensure(all({mul[g][x] for x in sub} == {mul[x][g] for x in sub} for g in range(n)), "notNormal")
    ensure(len(sub) not in (1, n), "trivialSubgroup")


def check_order(h):
    n, method, p, q, a = h
    ensure(max(n, p, q, a) <= MAX_ORDER and method < 4, "outOfRange")
    ensure(is_prime(p) and (method == 1 or is_prime(q)) and (method != 3 or is_prime(a)), "notPrime")
    if method == 0:
        ensure(q != p and n % p == 0 and n % q == 0, "factorizationMismatch")
        # for n = 0 every d divides n, and 0 divides d! for no d
        ensure(not any(n and n % d == 0 and factorial(d) % n == 0 for d in range(1 + p, n + 1, p)),
               "candidateSurvives")
    elif method == 1:
        ensure(a >= 2 and n == p ** a, "notPrimePower")
    elif method == 2:
        ensure(p != q and a != 0 and n == p ** a * q, "factorizationMismatch")
        ensure(all(pow(p, j, q) != 1 for j in range(1, a)), "powerIsOne")
    else:
        ensure(p < q < a and n == p * q * a, "factorizationMismatch")


def check_classes(h, t, v, label, r, s):
    n, e, k = h
    ensure(len(t) == n * n and len(v) == n and len(label) == n and len(r) == k and len(s) == k,
           "badShape")
    ensure(e < n and below(n, t, v, r) and below(k, label), "outOfRange")
    mul = group_rows(n, e, t, v)
    ensure([label[x] for x in r] == list(range(k)), "representativeMismatch")
    orbit = [{mul[mul[g][x]][v[g]] for g in range(n)} for x in range(n)]
    ensure(all({label[y] for y in orbit[x]} == {label[x]} for x in range(n)), "labelNotInvariant")
    ensure(all(x in orbit[r[label[x]]] for x in range(n)), "notConjugateToRep")
    ensure([label.count(i) for i in range(k)] == s, "classSizeMismatch")


def subset_sums(values):
    """All sums of sublists, as a set."""
    found = {0}
    for value in values:
        found |= {value + partial for partial in found}
    return found


def check_simple(h, s):
    n = h[0]
    ensure(1 < n <= MAX_ORDER and len(s) <= 8, "outOfRange")
    ensure(1 + sum(s) == n, "classSumMismatch")
    ensure(not any(n % (1 + total) == 0 for total in subset_sums(s) - {0, n - 1}), "divisorSumExists")


def check_no_subgroup(h, t, v, r, s):
    n, e, d = h
    ensure(len(t) == n * n and len(v) == n and len(r) == len(s), "badShape")
    ensure(e < n and below(n, t, v, r, s), "outOfRange")
    mul = group_rows(n, e, t, v)
    ensure(n == 2 * d, "notHalf")
    ensure([mul[x][x] for x in r] == s, "notSquare")
    ensure(len(set(s)) == len(s), "duplicateEntry")
    ensure(len(s) > d, "tooFewSquares")


def element_order(mul, e, x):
    """The order of an element, by repeated multiplication."""
    count, power = 1, x
    while power != e:
        count, power = count + 1, mul[power][x]
    return count


def check_spectrum(h, t, v, t2, v2):
    n, e, d, k, a, b = h
    ensure(len(t) == len(t2) == n * n and len(v) == len(v2) == n, "badShape")
    ensure(e < n and d < n and 0 < k <= MAX_SIZE and below(n, t, v, t2, v2), "outOfRange")
    one = group_rows(n, e, t, v)
    two = group_rows(n, d, t2, v2)
    counts = [sum(element_order(mul, unit, x) == k for x in range(n))
              for mul, unit in ((one, e), (two, d))]
    ensure(counts == [a, b], "spectrumMismatch")
    ensure(a != b, "spectraEqual")


def check_tower(h, t, v, level):
    n, e, k = h
    ensure(len(t) == n * n and len(v) == n and len(level) == n, "badShape")
    ensure(e < n and below(n, t, v) and below(k + 1, level), "outOfRange")
    mul = group_rows(n, e, t, v)
    ensure([x for x in range(n) if level[x] == 0] == [e], "towerBaseFails")
    pairs = list(product(range(n), repeat=2))
    ensure(all(level[mul[x][y]] <= max(level[x], level[y]) for x, y in pairs), "levelNotClosed")
    ensure(all(level[mul[mul[mul[x][y]][v[x]]][v[y]]] <= max(level[x], level[y], 1) - 1
               for x, y in pairs), "commutatorTooHigh")


CHECKERS = {
    1: (check_group, 3, (3,), (0,)), 2: (check_lagrange, 5, (3,), (0,)),
    3: (check_quotient, 7, (4,), (0, 2)), 4: (check_burnside, 5, (5,), (0, 2)),
    5: (check_necklace, 2, (4,), ()), 6: (check_sylow, 6, (7,), (0,)),
    7: (check_normal, 4, (2,), (0,)), 8: (check_order, 1, (5,), ()),
    9: (check_classes, 6, (3,), (0, 2)), 10: (check_simple, 2, (1,), ()),
    11: (check_no_subgroup, 5, (3,), (0,)), 12: (check_spectrum, 5, (6,), (0,)),
    13: (check_tower, 4, (3,), (0, 2)),
}


def verdict(kind, fields):
    """The verdict code; zero means accepted."""
    try:
        ensure(kind in CHECKERS, "unknownKind")
        checker, arity, header, sized = CHECKERS[kind]
        ensure(len(fields) == arity, "badArity")
        ensure(len(fields[0]) in header, "badShape")
        ensure(all(fields[0][position] <= MAX_SIZE for position in sized), "outOfRange")
        checker(*fields)
    except Fault as fault:
        return CODE[str(fault)]
    return 0


# ---------------------------------------------------------------------------
# Concrete groups
# ---------------------------------------------------------------------------

class Rng:
    """A small deterministic generator, the same on every Python version."""

    def __init__(self, seed):
        self.state = seed

    def below(self, bound):
        self.state = (self.state * 6364136223846793005 + 1442695040888963407) % 2 ** 64
        return (self.state >> 33) % bound

    def pick(self, items):
        return items[self.below(len(items))]

    def shuffled(self, items):
        rest = list(items)
        out = []
        while rest:
            out.append(rest.pop(self.below(len(rest))))
        return out


class Group:
    """A finite group with elements 0, ..., n - 1 and a multiplication table."""

    def __init__(self, mul):
        self.mul = mul
        self.n = len(mul)
        self.e = next(a for a in range(self.n) if mul[a] == list(range(self.n)))
        self.inv = [mul[a].index(self.e) for a in range(self.n)]

    @classmethod
    def of(cls, elements, times):
        index = {x: i for i, x in enumerate(elements)}
        return cls([[index[times(x, y)] for y in elements] for x in elements])

    def table(self):
        return [value for row in self.mul for value in row]

    def relabelled(self, order):
        """The same group with element order[i] renamed to i."""
        place = {x: i for i, x in enumerate(order)}
        return Group([[place[self.mul[x][y]] for y in order] for x in order])

    def conj(self, g, x):
        return self.mul[self.mul[g][x]][self.inv[g]]

    def generated(self, seeds):
        """The subgroup generated by some elements."""
        found = {self.e}
        frontier = [self.e]
        while frontier:
            fresh = {self.mul[x][s] for x in frontier for s in seeds} - found
            found |= fresh
            frontier = list(fresh)
        return frozenset(found)

    def subgroups(self):
        """All subgroups, by joining cyclic subgroups until nothing new appears."""
        cyclic = {self.generated([x]) for x in range(self.n)}
        found = set(cyclic)
        frontier = set(cyclic)
        while frontier:
            fresh = {self.generated(a | b) for a in frontier for b in cyclic if not b <= a} - found
            found |= fresh
            frontier = fresh
        return sorted(found, key=lambda s: (len(s), sorted(s)))

    def is_normal(self, sub):
        return all(self.conj(g, x) in sub for g in range(self.n) for x in sub)

    def is_abelian(self):
        return all(self.mul[a][b] == self.mul[b][a] for a in range(self.n) for b in range(a))

    def classes(self):
        """The conjugacy classes, each as a sorted list."""
        return sorted({tuple(sorted({self.conj(g, x) for g in range(self.n)})) for x in range(self.n)})

    def commutator(self, a, b):
        return self.mul[self.mul[self.mul[a][b]][self.inv[a]]][self.inv[b]]

    def derived_series(self):
        """The derived series, up to the first repetition."""
        series = [frozenset(range(self.n))]
        while True:
            last = series[-1]
            smaller = self.generated({self.commutator(a, b) for a in last for b in last})
            if smaller == last:
                return series
            series.append(smaller)

    def orders(self):
        return [element_order(self.mul, self.e, x) for x in range(self.n)]


def compose(s, t):
    return tuple(s[i] for i in t)


def is_even(s):
    return sum(s[i] > s[j] for j in range(len(s)) for i in range(j)) % 2 == 0


def symmetric(n):
    return Group.of(list(permutations(range(n))), compose)


def alternating(n):
    return Group.of([s for s in permutations(range(n)) if is_even(s)], compose)


def cyclic_product(*moduli):
    elements = list(product(*(range(modulus) for modulus in moduli)))
    return Group.of(elements, lambda x, y: tuple((a + b) % modulus for a, b, modulus in zip(x, y, moduli)))


def dihedral(n):
    elements = [(a, s) for s in (0, 1) for a in range(n)]
    return Group.of(elements, lambda x, y: ((x[0] + (-y[0] if x[1] else y[0])) % n, x[1] ^ y[1]))


def dicyclic(n):
    """Order 4 n; n = 2 is the quaternion group."""
    elements = [(a, s) for s in (0, 1) for a in range(2 * n)]
    return Group.of(elements, lambda x, y: (
        (x[0] + (-y[0] if x[1] else y[0]) + (n if x[1] and y[1] else 0)) % (2 * n), x[1] ^ y[1]))


def small_groups():
    """Every group with fewer than 12 elements up to isomorphism, and the groups of order 12."""
    found = {f"Z{n}": cyclic_product(n) for n in range(1, 13)}
    found.update({
        "Z2xZ2": cyclic_product(2, 2), "Z2xZ4": cyclic_product(2, 4), "Z2xZ2xZ2": cyclic_product(2, 2, 2),
        "Z3xZ3": cyclic_product(3, 3), "Z2xZ6": cyclic_product(2, 6),
        "S3": symmetric(3), "D4": dihedral(4), "Q8": dicyclic(2), "D5": dihedral(5),
        "D6": dihedral(6), "Dic3": dicyclic(3), "A4": alternating(4),
    })
    return found


GROUPS = small_groups()


# ---------------------------------------------------------------------------
# Building certificates
# ---------------------------------------------------------------------------

def group_cert(group):
    return 1, [[group.n, group.e, int(group.is_abelian())], group.table(), list(group.inv)]


def transversal(group, sub):
    """One representative of each left coset."""
    left = set(range(group.n))
    found = []
    while left:
        x = min(left)
        found.append(x)
        left -= {group.mul[x][y] for y in sub}
    return found


def lagrange_cert(group, sub):
    reps = transversal(group, sub)
    return 2, [[group.n, group.e, len(reps)], group.table(), list(group.inv), sorted(sub), reps]


def quotient_cert(group, sub):
    reps = transversal(group, sub)
    image = [next(i for i, r in enumerate(reps) if group.mul[group.inv[r]][x] in sub)
             for x in range(group.n)]
    other = Group([[image[group.mul[x][y]] for y in reps] for x in reps])
    return 3, [[group.n, group.e, other.n, other.e], group.table(), list(group.inv), other.table(),
               list(other.inv), image, sorted(sub)]


def orbits_of(move, m):
    """The orbits by search along the images."""
    left = set(range(m))
    found = []
    while left:
        orbit = {min(left)}
        frontier = list(orbit)
        while frontier:
            fresh = {image[x] for image in move for x in frontier} - orbit
            orbit |= fresh
            frontier = list(fresh)
        found.append(sorted(orbit))
        left -= orbit
    return found


def burnside_cert(group, move):
    m = len(move[0])
    reps = [orbit[0] for orbit in orbits_of(move, m)]
    total = sum(image[x] == x for image in move for x in range(m))
    return 4, [[group.n, group.e, m, len(reps), total], group.table(), list(group.inv),
               [value for image in move for value in image], reps]


def regular_move(group):
    return [list(row) for row in group.mul]


def conjugation_move(group):
    return [[group.conj(g, x) for x in range(group.n)] for g in range(group.n)]


def coset_move(group, sub):
    reps = transversal(group, sub)
    return [[next(i for i, r in enumerate(reps) if group.mul[group.inv[r]][group.mul[g][x]] in sub)
             for x in reps] for g in range(group.n)]


def colouring_move(group, move, colours):
    """The action on all colourings of the points, numbered in the order of `product`."""
    points = len(move[0])
    words = list(product(range(colours), repeat=points))
    index = {word: i for i, word in enumerate(words)}
    return [[index[tuple(word[move[group.inv[g]][x]] for x in range(points))] for word in words]
            for g in range(group.n)]


def necklace_cert(n, k, d):
    cycles = cycle_list(n, d)
    total = sum(k ** count for count in cycles)
    return 5, [[n, k, d, total // len(cycles)], cycles]


def prime_part(n, p):
    a = 0
    while n % p == 0:
        n //= p
        a += 1
    return a, n


def sylow_cert(group, p, g):
    a, m = prime_part(group.n, p)
    one = next(sub for sub in group.subgroups() if len(sub) == p ** a)
    two = {group.conj(g, x) for x in one}
    normal = [x for x in range(group.n) if {group.conj(x, y) for y in one} == one]
    return 6, [[group.n, group.e, p, a, m, group.n // len(normal), g], group.table(), list(group.inv),
               sorted(one), sorted(two), normal]


def normal_cert(group, sub):
    return 7, [[group.n, group.e], group.table(), list(group.inv), sorted(sub)]


def order_reasons(n):
    """All certificates of kind 8 for the order n."""
    primes = [p for p in range(2, n + 1) if is_prime(p) and n % p == 0]
    found = []
    for p in primes:
        a, rest = prime_part(n, p)
        found.append([n, 1, p, 0, a])
        found += [[n, 2, p, q, a] for q in primes if q == rest]
        found += [[n, 0, p, q, 0] for q in primes if q != p]
        found += [[n, 3, p, q, r] for q in primes for r in primes if p < q < r]
    return [header for header in found if verdict(8, [header]) == 0]


def classes_cert(group):
    parts = group.classes()
    label = [next(i for i, part in enumerate(parts) if x in part) for x in range(group.n)]
    return 9, [[group.n, group.e, len(parts)], group.table(), list(group.inv), label,
               [part[-1] for part in parts], [len(part) for part in parts]]


def no_subgroup_cert(group):
    roots = {}
    for x in range(group.n):
        roots.setdefault(group.mul[x][x], x)
    return 11, [[group.n, group.e, group.n // 2], group.table(), list(group.inv), list(roots.values()),
                list(roots)]


def spectrum_cert(one, two, k):
    return 12, [[one.n, one.e, two.e, k, one.orders().count(k), two.orders().count(k)],
                one.table(), list(one.inv), two.table(), list(two.inv)]


def tower_cert(group):
    series = group.derived_series()
    k = len(series) - 1
    level = [min(k - i for i, sub in enumerate(series) if x in sub) for x in range(group.n)]
    return 13, [[group.n, group.e, k], group.table(), list(group.inv), level]


def proper_normal(group):
    return [sub for sub in group.subgroups() if 1 < len(sub) < group.n and group.is_normal(sub)]


def valid_certificates():
    """The stored certificates that must be accepted."""
    rng = Rng(SEED)
    out = []
    named = {name: group.relabelled(rng.shuffled(range(group.n))) for name, group in GROUPS.items()}
    out += [group_cert(group) for group in named.values()]
    for name in ("Z6", "Z8", "S3", "D4", "Q8", "D5", "A4"):
        group = named[name]
        out += [lagrange_cert(group, sub) for sub in group.subgroups()[::2]]
        out += [quotient_cert(group, sub) for sub in group.subgroups() if group.is_normal(sub)][1:4]
        out.append(burnside_cert(group, conjugation_move(group)))
    for name in ("S3", "D4", "Q8"):
        out.append(burnside_cert(named[name], regular_move(named[name])))
        out.append(burnside_cert(named[name], coset_move(named[name], named[name].subgroups()[1])))
    for points, colours in ((3, 2), (3, 3), (4, 2), (5, 2)):
        turn = cyclic_product(points)
        out.append(burnside_cert(turn, colouring_move(turn, regular_move(turn), colours)))
    out += [necklace_cert(n, k, d) for d in (0, 1) for n in range(1, 13) for k in (2, 3)]
    out += [necklace_cert(7, 10, 0), necklace_cert(31, 32, 0), necklace_cert(32, 5, 1)]
    for name in ("Z6", "S3", "D4", "D5", "Z12", "D6", "Dic3", "A4"):
        group = named[name]
        for p in (2, 3, 5):
            if group.n % p == 0:
                out.append(sylow_cert(group, p, rng.below(group.n)))
    out.append(sylow_cert(named["S3"], 5, 1))
    for name in ("Z4", "Z2xZ2", "Z6", "S3", "Z8", "D4", "Q8", "Z9", "Z3xZ3", "D5", "D6", "Dic3", "A4"):
        out.append(normal_cert(named[name], rng.pick(proper_normal(named[name]))))
    out += [(8, [order_reasons(n)[0]]) for n in range(4, 60) if not is_prime(n)]
    out += [(8, [rng.pick(order_reasons(n))]) for n in (100, 105, 200, 255, 343, 441, 625, 700)]
    out += [classes_cert(named[name]) for name in ("Z3", "Z5", "S3", "D4", "Q8", "D5", "D6", "A4")]
    for sizes in SIMPLE_SIZES.values():
        out.append((10, [[1 + sum(sizes)], sizes]))
    out += [(10, [[p], [1] * (p - 1)]) for p in (2, 3, 5, 7)]
    out += [no_subgroup_cert(named["A4"]), no_subgroup_cert(GROUPS["A4"])]
    pairs = (("Q8", "D4", 2), ("Q8", "D4", 4), ("Z4", "Z2xZ2", 2), ("Z6", "S3", 6), ("Z8", "Z2xZ4", 8),
             ("Z9", "Z3xZ3", 9), ("D5", "Z10", 2), ("A4", "D6", 3), ("Z2xZ4", "D4", 4))
    out += [spectrum_cert(named[a], named[b], k) for a, b, k in pairs]
    out += [tower_cert(named[name]) for name in ("Z1", "Z7", "S3", "D4", "Q8", "D5", "D6", "A4")]
    return out


SIMPLE_SIZES = {
    "A5": [15, 20, 12, 12], "PSL(2,7)": [21, 56, 42, 24, 24], "A6": [45, 40, 40, 90, 72, 72],
    "PSL(2,11)": [55, 110, 110, 132, 132, 60, 60],
}


# ---------------------------------------------------------------------------
# Certificates with one chosen fault
# ---------------------------------------------------------------------------

def edited(cert, changes):
    """Replace entries: the keys are pairs (field, position), the values are the new entries."""
    kind, fields = cert
    fresh = [list(field) for field in fields]
    for (field, position), value in changes.items():
        fresh[field][position] = value
    return kind, fresh


def replaced(cert, field, values):
    kind, fields = cert
    return kind, [list(values) if i == field else list(old) for i, old in enumerate(fields)]


class Broken:
    """Builds, for each fault, a certificate with that fault from random choices."""

    def __init__(self, rng):
        self.rng = rng

    def group(self, *names):
        group = GROUPS[self.rng.pick(names or ("Z4", "Z5", "Z6", "S3", "Z7", "D4", "Q8", "Z2xZ2"))]
        return group.relabelled(self.rng.shuffled(range(group.n)))

    def other(self, bound, avoid):
        """A random number below the bound that is not in the given collection."""
        return self.rng.pick([value for value in range(bound) if value not in avoid])

    def unknown_kind(self):
        return self.rng.pick((0, 14, 15, 99)), group_cert(self.group())[1]

    def bad_arity(self):
        kind, fields = self.rng.pick((lagrange_cert, normal_cert))(*self.with_subgroup())
        return kind, fields[:-1] if self.rng.below(2) else fields + [[self.rng.below(5)]]

    def with_subgroup(self):
        group = self.group()
        return group, self.rng.pick(group.subgroups())

    def bad_shape(self):
        cert = lagrange_cert(*self.with_subgroup())
        field = self.rng.below(3)
        return replaced(cert, field, cert[1][field][:-1])

    def out_of_range(self):
        cert = lagrange_cert(*self.with_subgroup())
        field = 1 + self.rng.below(4)
        n = cert[1][0][0]
        return edited(cert, {(field, self.rng.below(len(cert[1][field]))): n + self.rng.below(3)})

    def duplicate_entry(self):
        cert = lagrange_cert(*self.with_subgroup())
        members = cert[1][3]
        return replaced(cert, 3, members + [self.rng.pick(members)])

    def identity_fails(self):
        group = self.group()
        return edited(group_cert(group), {(0, 1): self.other(group.n, {group.e})})

    def inverse_fails(self):
        group = self.group()
        x = self.rng.below(group.n)
        return edited(group_cert(group), {(2, x): self.other(group.n, {group.inv[x]})})

    def not_associative(self):
        group = self.group("Z5", "Z6", "S3", "Z7", "D4", "Q8")
        x = self.other(group.n, {group.e})
        y = self.other(group.n, {group.e, group.inv[x]})
        fresh = self.other(group.n, {group.mul[x][y], group.e})
        return edited(group_cert(group), {(1, x * group.n + y): fresh})

    def abelian_mismatch(self):
        cert = group_cert(self.group())
        return edited(cert, {(0, 2): 1 - cert[1][0][2]})

    def identity_missing(self):
        group, sub = self.with_subgroup()
        return replaced(lagrange_cert(group, sub), 3, sorted(sub - {group.e}))

    def not_closed(self):
        group = self.group("Z5", "Z6", "Z7", "Q8")
        x = self.rng.pick([y for y in range(group.n) if group.mul[y][y] != group.e])
        return replaced(lagrange_cert(group, frozenset({group.e})), 3, [group.e, x])

    def index_mismatch(self):
        cert = lagrange_cert(*self.with_subgroup())
        return edited(cert, {(0, 2): cert[1][0][2] + 1 + self.rng.below(3)})

    def not_transversal(self):
        group = self.group("Z4", "Z6", "S3", "D4", "Q8")
        sub = self.rng.pick([s for s in group.subgroups() if 1 < len(s) < group.n])
        cert = lagrange_cert(group, sub)
        reps = cert[1][4]
        i = self.rng.below(len(reps) - 1)
        return edited(cert, {(4, i): group.mul[reps[i + 1]][self.rng.pick(sorted(sub))]})

    def quotient(self):
        group = self.group("Z4", "Z6", "S3", "D4", "Q8")
        sub = self.rng.pick(proper_normal(group))
        return group, quotient_cert(group, sub)

    def not_homomorphism(self):
        group, cert = self.quotient()
        x = self.rng.below(group.n)
        return edited(cert, {(5, x): self.other(cert[1][0][2], {cert[1][5][x]})})

    def not_surjective(self):
        group, cert = self.quotient()
        return replaced(cert, 5, [cert[1][0][3]] * group.n)

    def kernel_mismatch(self):
        group, cert = self.quotient()
        extra = self.other(group.n, set(cert[1][6]))
        return replaced(cert, 6, cert[1][6] + [extra] if self.rng.below(2) else cert[1][6][1:])

    def action(self):
        group = self.group("Z4", "Z5", "S3", "Z6", "Q8", "D4")
        move = self.rng.pick((conjugation_move, regular_move))(group)
        return group, burnside_cert(group, move)

    def action_identity_fails(self):
        group, cert = self.action()
        x = self.rng.below(group.n)
        return edited(cert, {(3, group.e * group.n + x): self.other(group.n, {x})})

    def action_product_fails(self):
        group, cert = self.action()
        place = self.other(group.n, {group.e}) * group.n + self.rng.below(group.n)
        return edited(cert, {(3, place): self.other(group.n, {cert[1][3][place]})})

    def not_orbit_transversal(self):
        group = self.group("Z4", "S3", "D4", "Q8")
        cert = burnside_cert(group, conjugation_move(group))
        i = self.rng.below(len(cert[1][4]) - 1)
        return edited(cert, {(4, i): cert[1][4][i + 1]})

    def fixed_sum_mismatch(self):
        _, cert = self.action()
        return edited(cert, {(0, 4): cert[1][0][4] + 1 + self.rng.below(5)})

    def necklace(self):
        return necklace_cert(1 + self.rng.below(16), 2 + self.rng.below(6), self.rng.below(2))

    def cycle_count_mismatch(self):
        cert = self.necklace()
        place = self.rng.below(len(cert[1][1]))
        return edited(cert, {(1, place): cert[1][1][place] + 1})

    def colouring_count_mismatch(self):
        cert = self.necklace()
        return edited(cert, {(0, 3): cert[1][0][3] + 1 + self.rng.below(4)})

    def sylow(self, *names):
        group = self.group(*(names or ("Z6", "S3", "D5", "Z10")))
        p = self.rng.pick([q for q in (2, 3, 5) if group.n % q == 0])
        return group, sylow_cert(group, p, self.rng.below(group.n))

    def not_prime(self):
        _, cert = self.sylow()
        return edited(cert, {(0, 2): self.rng.pick((0, 1, 4, 6, 9))})

    def not_full_power(self):
        _, cert = self.sylow()
        position = 3 + self.rng.below(2)
        return edited(cert, {(0, position): cert[1][0][position] + 1})

    def order_mismatch(self):
        group, cert = self.sylow()
        return replaced(cert, 3 + self.rng.below(2), [group.e])

    def not_conjugate(self):
        group = self.group("S3", "D5")
        cert = sylow_cert(group, 2, self.rng.below(group.n))
        one = cert[1][3]
        g = self.rng.pick([x for x in range(group.n)
                           if {group.conj(x, y) for y in one} != set(cert[1][4])])
        return edited(cert, {(0, 6): g})

    def normalizer_mismatch(self):
        _, cert = self.sylow()
        return replaced(cert, 5, cert[1][5][1:])

    def sylow_count_mismatch(self):
        _, cert = self.sylow()
        return edited(cert, {(0, 5): cert[1][0][5] + 1 + self.rng.below(4)})

    def not_normal(self):
        group = self.group("S3", "D4", "D5")
        return normal_cert(group, self.rng.pick([s for s in group.subgroups() if not group.is_normal(s)]))

    def trivial_subgroup(self):
        group = self.group()
        return normal_cert(group, self.rng.pick((group.generated([]), range(group.n))))

    def not_prime_power(self):
        p = self.rng.pick((2, 3, 5))
        a = 1 + self.rng.below(4)
        return 8, [[p ** a + (a > 1) * (1 + self.rng.below(3)), 1, p, 0, a]]

    def factorization_mismatch(self):
        p, q, r = 2, self.rng.pick((3, 5)), self.rng.pick((7, 11))
        wrong = p * q * r + 1 + self.rng.below(4)
        return 8, [self.rng.pick(([wrong, 3, p, q, r], [wrong, 2, p, q, 2], [p * q * r, 0, p, 13, 0],
                                  [p * q * r, 3, q, p, r]))]

    def candidate_survives(self):
        return self.order_with("candidateSurvives", 0)

    def power_is_one(self):
        return self.order_with("powerIsOne", 2)

    def order_with(self, name, method):
        """A random header of kind 8 with the given method and fault."""
        while True:
            p, q = self.rng.pick((2, 3, 5, 7, 11)), self.rng.pick((2, 3, 5, 7, 11, 13))
            a = 1 + self.rng.below(5) if method == 2 else 0
            n = p ** a * q if method == 2 else p * q * (1 + self.rng.below(12))
            if verdict(8, [[n, method, p, q, a]]) == CODE[name]:
                return 8, [[n, method, p, q, a]]

    def classes(self):
        group = self.group("S3", "D4", "Q8", "D5")
        return group, classes_cert(group)

    def label_not_invariant(self):
        group, cert = self.classes()
        label = cert[1][3]
        x = self.rng.pick([y for y in range(group.n) if y not in cert[1][4]])
        return edited(cert, {(3, x): self.other(cert[1][0][2], {label[x]})})

    def not_conjugate_to_rep(self):
        """Merge two classes under one label."""
        _, (kind, fields) = self.classes()
        h, t, v, label, r, s = fields
        k = h[2] - 1
        return kind, [[h[0], h[1], k], t, v, [min(value, k - 1) for value in label], r[:-1], s[:-1]]

    def class_size_mismatch(self):
        _, cert = self.classes()
        place = self.rng.below(cert[1][0][2])
        return edited(cert, {(5, place): cert[1][5][place] + 1})

    def representative_mismatch(self):
        _, cert = self.classes()
        i = self.rng.below(cert[1][0][2] - 1)
        return edited(cert, {(4, i): cert[1][4][i + 1]})

    def class_sum_mismatch(self):
        sizes = list(self.rng.pick(list(SIMPLE_SIZES.values())))
        sizes[self.rng.below(len(sizes))] += 1 + self.rng.below(5)
        return 10, [[1 + sum(sizes) + 1 + self.rng.below(5)], sizes]

    def divisor_sum_exists(self):
        while True:
            sizes = [1 + self.rng.below(12) for _ in range(2 + self.rng.below(5))]
            if verdict(10, [[1 + sum(sizes)], sizes]) == CODE["divisorSumExists"]:
                return 10, [[1 + sum(sizes)], sizes]

    def halves(self):
        group = self.group("Z4", "Z6", "S3", "D4", "Q8")
        return group, no_subgroup_cert(group)

    def not_half(self):
        _, cert = self.halves()
        return edited(cert, {(0, 2): cert[1][0][2] + 1 + self.rng.below(3)})

    def not_square(self):
        group, cert = self.halves()
        place = self.rng.below(len(cert[1][4]))
        return edited(cert, {(4, place): self.other(group.n, {cert[1][4][place]})})

    def too_few_squares(self):
        return self.halves()[1]

    def spectra(self):
        one, two = self.rng.pick((("Q8", "D4"), ("Z4", "Z2xZ2"), ("Z6", "S3"), ("Z8", "Z2xZ4")))
        return spectrum_cert(self.group(one), self.group(two), 2)

    def spectrum_mismatch(self):
        cert = self.spectra()
        position = 4 + self.rng.below(2)
        return edited(cert, {(0, position): cert[1][0][position] + 1})

    def spectra_equal(self):
        name = self.rng.pick(("Q8", "D4", "S3", "Z6"))
        return spectrum_cert(self.group(name), self.group(name), 1 + self.rng.below(5))

    def tower(self):
        group = self.group("S3", "D4", "Q8", "D5")
        return group, tower_cert(group)

    def tower_base_fails(self):
        group, cert = self.tower()
        return edited(cert, {(3, self.other(group.n, {group.e})): 0})

    def level_not_closed(self):
        group, cert = self.tower()
        inner = [x for x in range(group.n) if cert[1][3][x] == 1]
        outer = [x for x in range(group.n) if cert[1][3][x] == 2]
        if len(inner) > 1 and self.rng.below(2):
            return edited(cert, {(3, self.rng.pick(inner)): 2})
        return edited(cert, {(3, self.rng.pick(outer)): 1})

    def commutator_too_high(self):
        group = self.group("S3", "D4", "Q8", "D5")
        cert = tower_cert(group)
        return edited(replaced(cert, 3, [int(x != group.e) for x in range(group.n)]), {(0, 2): 1})

    def build(self, name):
        """The certificate for a fault; the method name is the fault name in snake case."""
        method = "".join("_" + letter.lower() if letter.isupper() else letter for letter in name)
        return getattr(self, method)()


def tampered_certificates():
    """One stored certificate for each fault."""
    broken = Broken(Rng(SEED + 1))
    return [(name, broken.build(name)) for name in FAULTS.values()]


def perturbed(rng, cert):
    """A random small change of a certificate."""
    kind, fields = cert
    fresh = [list(field) for field in fields]
    choice = rng.below(20)
    if choice == 0:
        return 1 + rng.below(14), fresh
    if choice == 1:
        return kind, fresh[:-1]
    short = [i for i, field in enumerate(fresh) if len(field) <= 12]
    index = rng.pick(short) if choice < 14 and short else rng.below(len(fresh))
    field = fresh[index]
    if choice == 2 or not field:
        field.append(rng.below(9))
    elif choice == 3:
        field.pop(rng.below(len(field)))
    elif choice in (4, 5):
        i, j = rng.below(len(field)), rng.below(len(field))
        field[i], field[j] = field[j], field[i]
    elif choice in (6, 7, 8):
        i = rng.below(len(field))
        field[i] = field[i] + 1 if field[i] == 0 or rng.below(2) else field[i] - 1
    else:
        field[rng.below(len(field))] = rng.below(1 + max(field))
    return kind, fresh


def random_mutants(base):
    """Seeded mutants: chosen faults in random groups, and random changes of the stored ones."""
    rng = Rng(SEED + 2)
    broken = Broken(rng)
    names = list(FAULTS.values())
    small = [cert for cert in base if sum(map(len, cert[1])) <= 200]
    seen = {json.dumps(cert) for cert in base}
    out = []
    attempts = 0
    while len(out) < MUTANT_COUNT:
        attempts += 1
        need(attempts < 20 * MUTANT_COUNT, "the pool of mutants is too small")
        if len(out) % 2:
            cert = broken.build(names[(len(out) // 2) % len(names)])
        else:
            cert = perturbed(rng, rng.pick(small))
        text = json.dumps(cert)
        if text not in seen:
            seen.add(text)
            out.append(cert)
    return out


# ---------------------------------------------------------------------------
# What accepted certificates state, by other methods
# ---------------------------------------------------------------------------

SIMPLE_ORDERS = {60, 168, 360, 504, 660}


def brute_colourings(n, k, d):
    """The number of necklaces or bracelets, counted through the least word of each class."""
    count = 0
    for word in product(range(k), repeat=n):
        turned = [word[i:] + word[:i] for i in range(n)]
        if d:
            turned += [other[::-1] for other in turned]
        count += word == min(turned)
    return count


def totient(n):
    return sum(gcd(n, i) == 1 for i in range(1, n + 1))


def recheck_meaning(kind, fields):
    """Confirm the statement behind an accepted certificate by a different method."""
    h = fields[0]
    n = h[0]
    if kind not in (5, 8, 10):
        group = Group(rows(fields[1], n, n))
        need(group.e == h[1], "identity")
    if kind == 1:
        need((len(group.classes()) == n) == (h[2] == 1), "abelian means n classes")
    elif kind == 2:
        need(frozenset(fields[3]) in group.subgroups() and len(fields[3]) * h[2] == n, "Lagrange")
    elif kind == 3:
        need(group.is_normal(frozenset(fields[6])) and len(set(fields[6])) * h[2] == n, "quotient order")
        need(quotient_orders(group, frozenset(fields[6])) == sorted(Group(rows(fields[3], h[2], h[2])).orders()),
             "element orders in the quotient")
    elif kind == 4:
        found = orbits_of(rows(fields[3], n, h[2]), h[2])
        need(len(found) == h[3] and h[3] * n == h[4], "orbit count")
    elif kind == 5:
        k, d, s = h[1:]
        if k ** n <= 10000:
            need(brute_colourings(n, k, d) == s, "colourings one by one")
        else:
            moves = [[(i + a) % n for i in range(n)] for a in range(n)]
            if d == 1:
                moves += [[(a - i) % n for i in range(n)] for a in range(n)]
            need(sum(k ** len(orbits_of([move], n)) for move in moves) == len(moves) * s,
                 "cycles of every symmetry")
            need(d == 1 or n * s == sum(totient(c) * k ** (n // c) for c in range(1, n + 1) if n % c == 0),
                 "divisor formula")
    elif kind == 6:
        p, a, m, s = h[2:6]
        full = [sub for sub in group.subgroups() if len(sub) == p ** a]
        need(len(full) == s and s % p == 1 and m % s == 0, "Sylow count")
        need(all(any({group.conj(g, x) for x in full[0]} == sub for g in range(n)) for sub in full),
             "Sylow conjugacy")
        need((s == 1) == group.is_normal(full[0]), "unique means normal")
        need(all(any(sub <= top for top in full) for sub in group.subgroups()
                 if prime_part(len(sub), p)[1] == 1), "containment")
    elif kind == 7:
        need(frozenset(fields[3]) in proper_normal(group), "normal subgroup")
    elif kind == 8:
        need(not is_prime(n) and n not in SIMPLE_ORDERS, "order of a simple group")
    elif kind == 9:
        parts = group.classes()
        need(sorted(map(len, parts)) == sorted(fields[5]), "class sizes")
        center = sum(len(part) == 1 for part in parts)
        need(center + sum(len(part) for part in parts if len(part) > 1) == n, "class equation")
    elif kind == 10:
        need(is_prime(n) or n in SIMPLE_ORDERS, "simple order")
    elif kind == 11:
        need(n % h[2] == 0 and all(len(sub) != h[2] for sub in group.subgroups()), "missing order")
    elif kind == 12:
        second = Group(rows(fields[3], n, n))
        need(sorted(group.orders()) != sorted(second.orders()), "order spectra")
    elif kind == 13:
        series = group.derived_series()
        need(len(series[-1]) == 1 and len(series) - 1 <= h[2], "derived series")


def quotient_orders(group, sub):
    """The orders of the cosets, from the first power that falls into the subgroup."""
    found = []
    for x in transversal(group, sub):
        count, power = 1, x
        while power not in sub:
            count, power = count + 1, group.mul[power][x]
        found.append(count)
    return sorted(found)


# ---------------------------------------------------------------------------
# The main theorems on concrete groups
# ---------------------------------------------------------------------------

def projective(q):
    """PSL(2, q) for a prime q, as permutations of the q + 1 points of the projective line."""
    shift = tuple((x + 1) % q for x in range(q)) + (q,)
    flip = (q,) + tuple(-pow(x, -1, q) % q for x in range(1, q)) + (0,)
    found = {tuple(range(q + 1))}
    frontier = list(found)
    while frontier:
        fresh = {compose(s, x) for s in (shift, flip) for x in frontier} - found
        found |= fresh
        frontier = list(fresh)
    return sorted(found)


def class_sizes(elements):
    """Class sizes of a permutation group, without the class of 1."""
    def inverse(s):
        return tuple(sorted(range(len(s)), key=s.__getitem__))
    inverses = [(g, inverse(g)) for g in elements]
    left = set(elements) - {tuple(range(len(elements[0])))}
    sizes = []
    while left:
        x = min(left)
        part = {compose(compose(g, x), back) for g, back in inverses}
        sizes.append(len(part))
        left -= part
    return sizes


def concrete_report():
    """Tests on concrete groups. Every returned line is a confirmed fact."""
    lines = []
    five = alternating(5)
    parts = five.classes()
    need(sorted(map(len, parts)) == [1, 12, 12, 15, 20], "classes of A5")
    lines.append("A5: 60 elements, class sizes 1, 12, 12, 15, 20")
    for part in parts:
        need(len(five.generated(part)) == (1 if len(part) == 1 else 60), "normal closure in A5")
    lines.append("A5: the normal closure of every element other than 1 is the whole group")
    need(five.derived_series() == [frozenset(range(60))], "A5 is perfect")
    threes = [x for x, order in enumerate(five.orders()) if order == 3]
    need(len(threes) == 20 and len(five.generated(threes)) == 60, "three-cycles")
    lines.append("A5: equal to its derived subgroup, generated by its 20 cycles of length three")
    for name, elements in (("PSL(2,7)", projective(7)), ("PSL(2,11)", projective(11)),
                           ("A6", [s for s in permutations(range(6)) if is_even(s)])):
        need(sorted(class_sizes(elements)) == sorted(SIMPLE_SIZES[name]), name)
    lines.append("PSL(2,7), A6, PSL(2,11): stored class sizes confirmed")
    four = GROUPS["A4"]
    orders = sorted(len(sub) for sub in four.subgroups())
    need(orders == [1, 2, 2, 2, 3, 3, 3, 3, 4, 12], "subgroups of A4")
    lines.append("A4: subgroup orders " + ", ".join(map(str, orders)) + ", none of order 6")
    checked = 0
    for group in GROUPS.values():
        have = {len(sub) for sub in group.subgroups()}
        full = have == {d for d in range(1, group.n + 1) if group.n % d == 0}
        need(full or group is four, "converse of Lagrange")
        if group.n < 12:
            checked += 1
        if group.n < 6:
            need(group.is_abelian(), "abelian below 6")
        need(len(group.derived_series()[-1]) == 1, "solvable")
    lines.append(f"groups with fewer than 12 elements: {checked}, all satisfy the converse of Lagrange")
    need(not GROUPS["S3"].is_abelian(), "S3")
    for name, expected in (("Q8", {1: 1, 2: 1, 4: 6}), ("D4", {1: 1, 2: 5, 4: 2})):
        orders = GROUPS[name].orders()
        need({k: orders.count(k) for k in set(orders)} == expected, name)
    lines.append("order spectra: Q8 has 1, 1, 6 and D4 has 1, 5, 2 elements of orders 1, 2, 4")
    composite = [n for n in range(4, 60) if not is_prime(n)]
    need(all(order_reasons(n) for n in composite), "composite orders")
    need(not order_reasons(60), "order 60")
    sylow_only = [n for n in composite if len({p for p in range(2, n) if is_prime(p) and n % p == 0}) > 1
                  and not any(header[1] == 0 for header in order_reasons(n))]
    need(sylow_only == [30, 56], "orders that need counting")
    lines.append(f"composite orders below 60: {len(composite)}, all excluded; the Sylow test fails "
                 "for 30 and 56 only")
    larger = Group.of(list(permutations(range(4))), compose)
    for p, count in ((2, 3), (3, 4)):
        a = prime_part(24, p)[0]
        need(sum(len(sub) == p ** a for sub in larger.subgroups()) == count, "Sylow subgroups of S4")
    lines.append("S4: 3 Sylow 2-subgroups and 4 Sylow 3-subgroups")
    for p in (2, 3, 5, 7, 11, 13):
        need(all((k ** p - k) % p == 0 for k in range(50)), "Fermat")
    counted = 0
    for d in (0, 1):
        for n in range(1, 9):
            for k in (1, 2, 3):
                need(brute_colourings(n, k, d) == necklace_cert(n, k, d)[1][0][3], "necklaces")
                counted += 1
    lines.append(f"necklace and bracelet numbers confirmed by listing all colourings: {counted}")
    return lines


# ---------------------------------------------------------------------------
# Stored data
# ---------------------------------------------------------------------------

def build_package():
    """The certificates, the mutants and their codes."""
    base = valid_certificates()
    for kind, fields in base:
        need(verdict(kind, fields) == 0, f"generated certificate refused: {kind} {fields}")
    certificates = [{"class": "accepted", "kind": kind, "fields": fields, "code": 0}
                    for kind, fields in base]
    for name, (kind, fields) in tampered_certificates():
        need(verdict(kind, fields) == CODE[name],
             f"tampered certificate: expected {name}, found {verdict(kind, fields)}")
        certificates.append({"class": "tampered", "kind": kind, "fields": fields, "code": CODE[name]})
    mutants = [{"kind": kind, "fields": fields, "code": verdict(kind, fields)}
               for kind, fields in random_mutants(base)]
    return certificates, mutants


def json_lines(items):
    body = ",\n".join("  " + json.dumps(item) for item in items)
    return "[\n" + body + "\n]\n"


def in_row_order(entries):
    """The order of the rows in Lean: part number i holds every entry i, i + PARTS, and so on."""
    return [item for start in range(PARTS) for item in entries[start::PARTS]]


def render_lean(entries):
    """The Lean files that make the kernel evaluate the checker on every row.

    The rows are spread over several files, so that they are checked in parallel.
    """
    note = "This file is written by `src/verify_independent.py --write`."
    files = {}
    for part in range(PARTS):
        text = ",\n  ".join(f"({item['kind']}, {json.dumps(item['fields'])}, {item['code']})"
                            for item in entries[part::PARTS])
        files[f"Parity/Part{part}.lean"] = "\n".join([
            f"import {LIBRARY}.Soundness\n",
            f"/-! {note} A row is a kind, the fields, and the verdict code. -/\n",
            f"namespace {LIBRARY}\n",
            f"set_option maxRecDepth 100000 in\n/-- Part {part} of the parity rows. -/\n"
            f"def rows{part} : List (Nat × List (List Nat) × Nat) := [\n  {text}]\n",
            f"theorem parity{part} : rows{part}.all rowOk = true := by decide +kernel\n",
            f"end {LIBRARY}\n"])
    names = " ++ ".join(f"rows{part}" for part in range(PARTS))
    lemmas = ", ".join(f"parity{part}" for part in range(PARTS))
    files["ParityData.lean"] = "\n".join([
        "\n".join(f"import {LIBRARY}.Parity.Part{part}" for part in range(PARTS)) + "\n",
        f"/-!\n# Parity of the Lean checker and the Python checker\n\n{note}\n-/\n",
        f"namespace {LIBRARY}\n",
        "/-- All rows. -/\ndef allRows : List (Nat × List (List Nat) × Nat) :=\n"
        f"  {names}\n",
        "/-- **Parity.** On every row the verdict of the Lean checker, computed by the kernel, "
        "equals the\nverdict of the Python program, fault code included. -/\n"
        "theorem parity : allRows.all rowOk = true := by\n"
        f"  simp only [allRows, List.all_append, {lemmas},\n    Bool.and_self]\n",
        f"theorem allRows_length : allRows.length = {len(entries)} := by decide +kernel\n",
        "/-- Every accepted row states a true theorem. -/\n"
        "theorem accepted_rows_valid (r : Nat × List (List Nat) × Nat) (hr : r ∈ allRows)\n"
        "    (h0 : r.2.2 = 0) : Valid ⟨r.1, r.2.1⟩ := by\n"
        "  have h := List.all_eq_true.1 parity r hr\n"
        "  rw [rowOk, beq_iff_eq, h0, code_eq_zero] at h\n"
        "  exact check_sound _ h\n",
        f"end {LIBRARY}\n"])
    return files


def paths():
    return (ROOT / "certificates.json", ROOT / "mutants.json", ROOT / LIBRARY,
            ROOT / "lean_verdicts.txt")


def write_files():
    certificates, mutants = build_package()
    cert_path, mutant_path, lean_dir, _ = paths()
    cert_path.write_text(json_lines(certificates), encoding="utf-8")
    mutant_path.write_text(json_lines(mutants), encoding="utf-8")
    (lean_dir / "Parity").mkdir(exist_ok=True)
    for name, text in render_lean(certificates + mutants).items():
        (lean_dir / name).write_text(text, encoding="utf-8")


def compare_package(entries, lean_codes):
    """Every entry must have its recorded code, in Python and in Lean."""
    need(len(entries) == len(lean_codes), "row counts differ")
    for index, (item, code) in enumerate(zip(entries, lean_codes)):
        ours = verdict(item["kind"], item["fields"])
        need(ours == item["code"], f"row {index}: recorded {item['code']}, computed {ours}")
        need(ours == code, f"row {index}: Lean says {code}, Python says {ours}")


def reject_tampered_packages(entries, lean_codes):
    """Change the stored package in eight ways. Each change must be noticed."""
    first_bad = next(index for index, item in enumerate(entries) if item["code"])

    def changed(index, key, value):
        copy = list(entries)
        copy[index] = {**copy[index], key: value}
        return copy

    def index_of(kind):
        return next(index for index, item in enumerate(entries)
                    if item["kind"] == kind and item["code"] == 0)

    sylow, simple = index_of(6), index_of(10)
    header = list(entries[sylow]["fields"][0])
    header[5] += 1
    sizes = list(entries[simple]["fields"][1])
    attempts = [
        (changed(first_bad, "code", 0), lean_codes),
        (changed(0, "code", 20), lean_codes),
        (changed(0, "kind", 14), lean_codes),
        (changed(sylow, "fields", [header] + entries[sylow]["fields"][1:]), lean_codes),
        (changed(simple, "fields", [entries[simple]["fields"][0], sizes + [1]]), lean_codes),
        (entries[:-1], lean_codes),
        (entries, lean_codes[:first_bad] + [0] + lean_codes[first_bad + 1:]),
        (entries, lean_codes[1:] + lean_codes[:1]),
    ]
    refused = 0
    for package, codes in attempts:
        try:
            compare_package(package, codes)
        except ValueError:
            refused += 1
    need(refused == len(attempts), "a tampered package was accepted")
    return refused


def main():
    if sys.argv[1:] == ["--write"]:
        write_files()
        return
    need(not sys.argv[1:], "usage: verify_independent.py [--write]")
    cert_path, mutant_path, lean_dir, verdict_path = paths()
    certificates = json.loads(cert_path.read_text(encoding="utf-8"))
    mutants = json.loads(mutant_path.read_text(encoding="utf-8"))
    entries = certificates + mutants
    lean_codes = [int(line) for line in verdict_path.read_text(encoding="utf-8").split()]
    compare_package(in_row_order(entries), lean_codes)
    for name, text in render_lean(entries).items():
        need((lean_dir / name).read_text(encoding="utf-8") == text, f"Lean rows differ: {name}")
    built_certificates, built_mutants = build_package()
    need(built_certificates == certificates, "stored certificates differ from the generated ones")
    need(built_mutants == mutants, "stored mutants differ from the generated ones")

    accepted = [item for item in entries if item["code"] == 0]
    for item in accepted:
        recheck_meaning(item["kind"], item["fields"])
    expected = set(FAULTS)
    need({item["code"] for item in mutants} - {0} == expected, "a fault code is missing: mutants")
    need({item["code"] for item in certificates} - {0} == expected, "a fault code is missing: stored")

    stored_ok = sum(item["code"] == 0 for item in certificates)
    mutant_ok = sum(item["code"] == 0 for item in mutants)
    print(f"stored certificates: {len(certificates)} ({stored_ok} accepted, "
          f"{len(certificates) - stored_ok} tampered and refused with the expected code)")
    print(f"random mutants: {len(mutants)} ({len(mutants) - mutant_ok} refused, "
          f"{mutant_ok} still true)")
    print(f"Lean kernel and Python agree on {len(entries)} of {len(lean_codes)} verdicts, "
          "fault codes included")
    print(f"fault codes hit by the mutants: {len(expected)} of {len(FAULTS)}")
    for code, name in sorted(FAULTS.items()):
        total = sum(item["code"] == code for item in mutants)
        print(f"  {code:3d} {name}: {total}")
    print(f"accepted statements confirmed in a second way: {len(accepted)}")
    for line in concrete_report():
        print(line)
    print(f"tampered packages refused: {reject_tampered_packages(in_row_order(entries), lean_codes)}")
    print("all checks passed")


if __name__ == "__main__":
    main()
