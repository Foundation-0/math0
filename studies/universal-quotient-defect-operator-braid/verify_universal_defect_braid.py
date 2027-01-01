"""Exact witnesses and finite exhaustions for the quotient-defect theorems."""

import ast
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial, gcd, prod
from pathlib import Path
from importlib.util import module_from_spec, spec_from_file_location


ROOT = Path(__file__).resolve().parent
SPEC = spec_from_file_location("defect", ROOT / "universal_defect_core.py")
D = module_from_spec(SPEC)
SPEC.loader.exec_module(D)


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def hygiene():
    for path in (Path(__file__), ROOT / "universal_defect_core.py"):
        tree = ast.parse(path.read_text(encoding="utf-8"))
        for node in ast.walk(tree):
            check(not isinstance(node, ast.Assert), "assertion not allowed")
            if isinstance(node, ast.Constant):
                check(not isinstance(node.value, (float, complex)), "inexact constant")


def test_squares():
    for a, b, x in product(range(-2, 3), repeat=3):
        f = lambda u: u*u + 1
        g = lambda u: 2*u - 5
        F = lambda u: 3*u
        G = lambda u: a*u
        pi = lambda u: u % 5
        rho = lambda u: u % 7
        sigma = lambda u: b*u
        lhs = D.square_defect(lambda u: g(f(u)), lambda u: G(F(u)), pi, sigma, x)
        rhs = G(D.square_defect(f, F, pi, rho, x)) + D.square_defect(g, G, rho, sigma, f(x))
        check(lhs == rhs, "composition with additive outer law")
    check(2**2 - 1**2 != (2-1)**2, "nonadditive boundary")


def test_sections():
    for b in range(2, 13):
        ordinary = lambda x: x % b
        high = lambda x: (x * x + x) % b
        other = lambda x: x % b + b * high(x)
        for section in (ordinary, other):
            c = [[D.section_carry(b, section, x, y) for y in range(b)] for x in range(b)]
            for x, y, z in product(range(b), repeat=3):
                check((c[x][y] + c[(x + y) % b][z] -
                       c[y][z] - c[x][(y + z) % b]) % b == 0, "central cocycle")
                shift = 0 if section is ordinary else high(x) + high(y) - high(x + y)
                check(c[x][y] == ((x + y) // b + shift) % b, "coboundary")
            check(sum(row[1] for row in c) % b == 1, "section cannot split")
    for p in (2, 3, 5, 7):
        for x, y in product(range(p), repeat=2):
            c = D.witt(p, x, y)
            mixed = sum((comb(p, j) // p) * x**j * y**(p-j) for j in range(1, p))
            check(c == -mixed % p, "polarization")
            check(D.tau(p, x * y) == D.tau(p, x) * D.tau(p, y) % (p*p),
                  "multiplicative section")
            diff = D.square_defect(lambda t: sum(t) % p, sum,
                                   lambda t: tuple(D.tau(p, u) for u in t),
                                   lambda t: D.tau(p, t), (x, y))
            check(diff % (p*p) == p * c, "section square")
            check((sum((x, y)) % p - (x % p + y % p)) % p == 0, "true quotient")
    check(D.witt(3, 1, 1) == 1 and D.witt(3, 2, 2) == 2,
          "ordinary and Witt values differ")
    print("Sections  bases 2..12  cocycle, change of section and nonsplitting OK")


def test_newton():
    for p in (2, 3, 5):
        q = p * p
        counts = Counter()
        for alpha in product(range(q), repeat=2):
            a = prod(factorial(j) for j in alpha)
            valuation = 0
            while a % p == 0:
                a //= p
                valuation += 1
            check(valuation == D.newton_layer(p, alpha), "factorial valuation")
            counts[min(2, valuation)] += 1
        check(counts == {0: q, 1: 2*q, 2: q*q-3*q}, "Smith multiplicities")
        for j, x in product(range(q), repeat=2):
            check(prod(x - i for i in range(j)) == comb(x, j) * factorial(j),
                  "Newton evaluation")
        for x in range(q):
            check(p * (x**p - x) % q == 0 and p * (p*x**(p-1) - 1) % q == q-p,
                  "formal derivative counterexample")
            for i, h in product(range(q), range(p)):
                f = lambda u: pow(u[0], i, q)
                slope = 0 if not i else i * pow(x, i-1, p) * h % p
                check(D.fibre_slope(p, f, (x,), (h,)) == slope, "first jet")
    print("Newton layers  p=2,3,5  binary image lengths 16,36,100 OK")


def test_codes():
    for p, expected in ((2, {0: 1, 7: 1}), (3, {0: 1, 9: 26})):
        pts = D.projective_points(p, 3)
        matrix = list(zip(*(D.moments(p, 3, [(1, v)]).values() for v in pts)))
        reduced, pivots = D.reduce_rows(matrix, p)
        free = sorted(set(range(len(pts))) - set(pivots))
        counts = Counter()
        for z in product(range(p), repeat=len(free)):
            w = [0] * len(pts)
            for j, a in zip(free, z):
                w[j] = a
            for j, row in zip(pivots, reduced):
                w[j] = -D.dot(row, w) % p
            check(all(D.dot(row, w) % p == 0 for row in matrix), "kernel")
            counts[sum(bool(x) for x in w)] += 1
        check(counts == expected, "projective distance")
        print("Plane p=%d  moment rank=%d  weight counts=%s" % (p, len(pivots), dict(counts)))
    for p in (2, 3, 5, 7):
        block = ([(1, v) for v in D.projective_points(2, 3)] if p == 2 else
                 [(w, (1, a, b)) for a, w in enumerate((1, -2, 1)) for b in range(p)])
        line = [(1, (1, t)) for t in range(p)]
        if p == 2:
            line.append((1, (0, 1)))
        check(all(sum(w * v[i] for w, v in line) % p == 0 for i in range(2)),
              "low digit cancellation")
        observed = []
        for probes, d in ((block, 3), (block[:-1], 3), (line, 2)):
            tensor = D.moments(p, d, probes)
            ranks = D.flattened_ranks(p, d, tensor)
            m = D.observed_carry(p, d, probes)
            r = D.rank(m, p)
            check(sum(ranks) == r and (not any(tensor.values())) == (r == 0),
                  "carry rank transfer")
            observed.append(r)
        check(observed == [0, p-1, 2*p-2], "extremizers")
        print("Carry ranks p=%d  block, deletion, balanced line=%s" % (p, observed))


def test_lift():
    p = 3
    merged = Counter()
    for a, b in product(range(p), repeat=2):
        for v in ((1, a, b, 0), (a, 1, 0, b)):
            scale = next(x for x in v if x)
            merged[tuple((x * scale) % p for x in v)] += scale
    vectors = [tuple((x * w) % p for x in v) for v, w in merged.items() if w % p]
    check(len(vectors) == 15 and not any(D.moments(p, 4, [(1, v) for v in vectors]).values()),
          "merged cancellation")
    diagonal = tuple(sum(pow(x, 3, 9) for x in col) % 9 for col in zip(*vectors))
    check(diagonal == (6, 6, 0, 0), "diagonal obstruction")
    triples = [(v, v, v) for v in vectors]
    target = [0] * 64
    carry, r, aug, lifted = D.first_lift(p, triples, target)
    check((r, aug) == (60, 60) and lifted is not None, "independent factors")
    check(all(x % 9 == 0 for x in D.tensor_sum(lifted, 4)), "explicit lift")
    check(all((a - b) % p == 0 for old, new in zip(triples, lifted)
              for v, w in zip(old, new) for a, b in zip(v, w)), "lift residues")
    c, t, at, fail = D.first_lift(p, triples, target, tied=True)
    check(c == carry and at == t + 1 and fail is None, "tied failure")
    plane = [((1, a, b),) * 3 for a, b in product(range(3), repeat=2)]
    same = D.first_lift(p, plane, [0] * 27, tied=True)[-1]
    check(same is not None and all(x % 9 == 0 for x in D.tensor_sum(same, 3)),
          "plane tied lift")
    print("Ternary 15 cubes  diagonal=%s  ranks=%d/%d tied, %d/%d free" %
          (diagonal, t, at, r, aug))


def test_flags():
    plane = ((1, 0), (0, 1))
    lines = ((1, 0), (0, 1), (1, 1))
    flags = [(plane, (v,), ()) for v in lines]
    for P, Q in product(flags, repeat=2):
        pos = D.jet_position(P, Q, 2)
        check(pos == ((0, 0) if P == Q else (-1, 1)), "line positions")
        check(sum(pos) == 0 and sum(map(abs, pos)) == 2 * (P != Q), "unsigned loss")
    for x, y in product(range(4), repeat=2):
        P, Q = [((1,),)] * (x+1) + [()], [((1,),)] * (y+1) + [()]
        check(D.jet_position(P, Q) == (y-x,), "one-dimensional position")
    I = plane
    N = ((0, 1), (0, 0))
    E, F = ((1, 0), (0, 0)), ((0, 0), (0, 1))
    for basis, r in (((I,), 1), ((E, F), 2), ((I, N), 1)):
        gram = D.trace_pairing(basis, basis)
        check(D.rank(gram) == r, "trace rank")
    check(D.trace_pairing((I, N), (I, N)) == ((2, 0), (0, 0)), "trace radical")
    print("Flags  9 line pairs  trace ranks 1,2,1  loss and radical OK")


def test_observation():
    shift = ((0, 1, 0), (0, 0, 1), (1, 0, 0))
    for sensor, expected in ((((1, 0, 0),), [1, 2, 3, 3]),
                             (((1, -1, 0),), [1, 2, 2, 2])):
        matrices = [D.delay_matrix(shift, sensor, k) for k in range(1, 5)]
        check([D.rank(m) for m in matrices] == expected, "rational observability")
        check(all(not sum(row) for row in matrices[-1]) == (expected[-1] == 2),
              "constant hidden direction")
    P = (0, 0, 1)
    for T, expected in (((0, 1, 2), 0), ((1, 2, 0), Fraction(1, 3))):
        check(D.word_stats((P[x], P[T[x]]) for x in range(3)) == (2, 1, expected),
              "collision and pair ambiguity")
    unit = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    flags = [[D.kernel(D.delay_matrix(shift, [v], t), 3) for t in range(4)] for v in unit]
    for i, j in product(range(3), repeat=2):
        pos = D.jet_position(flags[i], flags[j])
        gains = [D.rank(D.delay_matrix(shift, [unit[i], unit[j]], k)) - k
                 for k in range(1, 4)]
        check(sum(gains) == -sum(t for t in pos if t < 0), "fusion identity")
        check(gains == ([0, 0, 0] if i == j else [1, 1, 0]), "fusion profile")
    print("Observers  delay ranks 1233,1222  collision 0 and 1/3 OK")


def test_clocks():
    schedules = ((0,), (0, 1), (0, 2), (0, 3), (0, 2, 3))
    tested = 0
    for a, n in product(range(1, 4), range(1, 9)):
        for times in schedules:
            factors = D.clock_factors(a, n, times)
            g, h, c = factors
            check(g % c == h % g == 0, "nested divisors")
            for index, period in ((1, c), (2, h)):
                values = [D.clock_profile(factors, q)[index] for q in range(1, period + 1)]
                check(values[-1] == max(values) and values.count(values[-1]) == 1,
                      "exact least period")
        for q in range(2, 9):
            grid = list(product(range(q), repeat=2))
            orbits = {}
            for u in grid:
                orbit = [u]
                for _ in range(max(n, 3)):
                    x, y = orbit[-1]
                    orbit.append(((a*x + y) % q, x))
                if orbit[n] == u:
                    orbits[u] = orbit
            for times in schedules:
                factors = D.clock_factors(a, n, times)
                size, d, count = D.clock_profile(factors, q)
                check(size == len(orbits), "return count")
                for row in grid:
                    kernel = sum(all(D.dot(row, orbit[t]) % q == 0 for t in times)
                                 for orbit in orbits.values())
                    check(kernel >= d and kernel % d == 0, "minimax divisibility")
                    if gcd(q, row[0]**2 - a*row[0]*row[1] - row[1]**2) == 1:
                        check(kernel == d, "cyclic sensor")
                    if (a, n, q, times, row) == (2, 2, 2, (0, 1), (1, 1)):
                        check((kernel, d) == (2, 1), "primitive suboptimal")
                words = [tuple(o[t][0] for t in times) for o in orbits.values()]
                check(Counter(words) == dict.fromkeys(set(words), d) and len(set(words)) == count,
                      "uniform delay fibres")
                if len(times) > 1:
                    before = D.clock_profile(D.clock_factors(a, n, times[:-1]), q)[1]
                    check(D.word_stats(words) ==
                          (size // before, size * (before-1) // 2, 1-Fraction(d, before)),
                          "clock collision")
                tested += 1
            if (a, n, q) == (1, 3, 2):
                check([D.clock_profile(D.clock_factors(a, n, (0, s)), q)[1]
                       for s in (1, 3)] == [1, 2], "aliasing by sampling")
            if n == 1:
                for u, v in grid:
                    seen = {( (u*x + v*y) % q, (u*(a*x+y) + v*x) % q) for x, y in grid}
                    check((len(seen) == q*q) == (gcd(q, u*u-a*u*v-v*v) == 1),
                          "full orbit necessity")
    print("Return observers  %d schedules with all scalar rows  exact periods OK" % tested)


def test_greedy():
    beta = Fraction(3722, 2705)
    counts = []
    for k in range(1, 6):
        hits = set()
        for word in product(range(2), repeat=k):
            x = sum(d * beta**(k-1-j) for j, d in enumerate(word)) / (beta**k - 1)
            y = x
            for d in word:
                if not (0 <= y < 1 and (beta*y) // 1 == d):
                    break
                y = beta*y - d
            else:
                check(y == x, "word closure")
                hits.add(x)
        counts.append(len(hits))
    check(counts == [1, 1, 1, 1, 6], "rational least period")
    check((3**2-2**2) % 5 == 0 and all(r % 2 or (5-r) % 2 for r in range(1, 5)),
          "divisibility is insufficient")
    print("Rational greedy clock  fixed point counts=%s" % counts)


def test_radix():
    tested = 0
    for b in range(2, 13):
        for n, k in product(range(b*b), (2, 3)):
            raw = D.raw_power(n, b, k)
            out, carries = D.normalize(raw, b)
            check(out == D.digits(n**k, b), "ordinary power")
            mass = sum(D.digits(n, b))**k
            check(sum(raw) == mass and mass - sum(out) == (b-1)*sum(carries),
                  "mass identity")
            check(any(carries) == (max(raw) >= b), "local carry test")
            if mass < b:
                check(not any(carries), "sparse bound")
            tested += 1
        for parts in combinations(range(b + 1), 2):
            i, j = parts
            columns = (i, j-i, b-j)
            check(any(D.normalize(columns, b)[1]) == (max(columns) == b),
                  "equal mass boundary")
    check(D.normalize((2,), 2) == ((0, 1), (1, 0)), "single carry")
    check(not any(D.normalize((1, 1), 2)[1]), "spread mass")
    check(sum(D.digits(3**2, 2)) == 2 and any(D.normalize(D.raw_power(3, 2, 2), 2)[1]),
          "power carries")
    check(sum(D.digits(2**2, 3)) < 3 and any(D.normalize(D.raw_power(2, 3, 2), 3)[1]),
          "small final sum")
    check(not any(D.normalize(D.raw_power(4, 3, 2), 3)[1]), "spread square")
    print("Radix  %d powers  mass, local flows and boundary controls OK" % tested)


def main():
    hygiene()
    test_squares()
    test_sections()
    test_newton()
    test_codes()
    test_lift()
    test_flags()
    test_observation()
    test_clocks()
    test_greedy()
    test_radix()
    print("PASS")


if __name__ == "__main__":
    main()
