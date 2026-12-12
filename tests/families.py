"""Independent closed-form checks on the published graph witnesses."""

from collections import Counter
from fractions import Fraction as Q
from math import comb, prod

from spectral_flow.core import require


class _Case:
    def __init__(self, catalogue, name):
        require(name in catalogue, f"missing family member {name}")
        self.name = name
        lines = catalogue[name].splitlines()
        kind, self.n, self.m, _ = map(int, lines[0].split())
        require(kind != 3, f"{name} needs a graph certificate")
        stop = 3 + 3 * self.m
        self.profile = Counter()
        for i in range(3, stop, 3):
            _, _, t, forman = map(int, lines[i].split())
            ordinary = Q(lines[i + 1].split()[1])
            scaled = 2 * Q(lines[i + 2].split()[1])
            self.profile[t, forman, ordinary, scaled] += 1
        mask, vol, boundary, _, ties, h = lines[stop].split()
        self.cut = tuple(map(int, (mask, vol, boundary, ties)))
        self.h = Q(h)
        self.coeff = tuple(map(int, lines[stop + 1].split()))
        self.lo, self.hi = map(Q, lines[stop + 2].split())

    def expect(self, condition, what):
        require(condition, f"{self.name} failed {what}")

    def determinant(self, formula):
        # Interpolation uniqueness gives a polynomial identity, multiplicities included.
        self.expect(len(self.coeff) == self.n + 1, "degree")
        for x in range(self.n + 1):
            actual = sum(a * x**i for i, a in enumerate(self.coeff))
            self.expect(actual == formula(x), "spectral factorization")

    def uniform(self, t, forman, ordinary, scaled):
        self.expect(self.profile == {(t, forman, ordinary, scaled): self.m},
                    "edge curvatures")

    def gap(self, value):
        self.expect(self.lo == self.hi == value, "exact gap")


def _complete(catalogue, n, name, t):
    a = _Case(catalogue, name)
    s = n // 2
    gap = Q(n, n - 1)
    a.expect((a.n, a.m) == (n, comb(n, 2)), "complete graph size")
    a.expect(a.h == Q(n - s, n - 1), "complete graph conductance")
    a.expect(a.cut == (2**s - 1, s * (n - 1), s * (n - s), comb(n, s)),
             "balanced subsets")
    a.determinant(lambda x: (n - 1) * x * ((n - 1) * x - n)**(n - 1))
    a.uniform(t, 6 - 2 * n + 3 * t, Q(n - 2, n - 1), gap)
    a.gap(gap)


def _cube(catalogue, d):
    a = _Case(catalogue, f"q{d}")
    half = 2**(d - 1)
    a.expect(a.n == 2 * half and a.m == d * half, "cube size")
    a.expect(a.h == Q(1, d) and a.cut == (2**half - 1, d * half, half, 2 * d),
             "coordinate cuts")
    a.determinant(lambda x: prod((d * x - 2 * j)**comb(d, j) for j in range(d + 1)))
    a.uniform(0, 4 - 2 * d, 0, Q(2, d))
    a.gap(2 * a.h)


def _cycle(catalogue, n):
    a = _Case(catalogue, f"c{n}")
    s = n // 2
    a.expect(a.n == a.m == n, "cycle size")
    a.expect(a.h == Q(1, s) and a.cut == (2**s - 1, 2 * s, 2, n), "shorter arcs")
    a.uniform(0, 0, 0, Q(1, 2) if n == 5 else 0)

    def formula(x):
        # 2(T_n(x-1) - (-1)^n) from the Fourier modes of the cycle.
        prev, term = 1, x - 1
        for _ in range(2, n + 1):
            prev, term = term, 2 * (x - 1) * term - prev
        return 2 * (term - (-1)**n)

    a.determinant(formula)
    a.expect(2 * a.h**2 < a.lo <= a.hi < 5 * a.h**2, "quadratic gap")


def _barbell(catalogue, m):
    a = _Case(catalogue, f"barbell{m}")
    b = m * (m - 1)
    a.expect(a.n == 2 * m and a.m == b + 1, "barbell size")
    a.expect(a.h == Q(1, b + 1) and a.cut == (2**m - 1, b + 1, 1, 2), "bridge cut")
    bridge = Q(4, m) - 2
    a.expect(a.profile == {
        (0, 4 - 2 * m, bridge, bridge): 1,
        (m - 2, m - 1, Q(m - 2, m), 1 - Q(m - 2, b)): 2 * (m - 1),
        (m - 2, m, Q(m - 2, m - 1), Q(m, m - 1)): (m - 1) * (m - 2),
    }, "bridge, incident and interior curvatures")

    def odd(x):
        # Antisymmetric functions constant on each clique interior.
        return b * x**2 - (m**2 + m - 1) * x + 2

    a.determinant(lambda x: odd(x) * x * (b * x - b - 1)
                  * ((m - 1) * x - m)**(2 * m - 4))
    a.expect(0 < a.lo <= a.hi < Q(1, m - 1) and odd(a.lo) >= 0 >= odd(a.hi),
             "smaller antisymmetric root")
    return a.lo, a.hi


def _exceptional(catalogue):
    octa = _Case(catalogue, "octa")
    octa.uniform(2, 2, Q(1, 2), 1)
    octa.gap(1)
    octa.determinant(lambda x: 4 * x * (4 * x - 6)**2 * (4 * x - 4)**3)

    icosa = _Case(catalogue, "icosa")
    icosa.uniform(2, 0, Q(1, 5), Q(2, 5))
    icosa.determinant(lambda x: 5 * x * (5 * x - 6)**5 * ((5 * x - 5)**2 - 5)**3)

    petersen = _Case(catalogue, "petersen")
    petersen.uniform(0, -2, Q(-1, 3), 0)
    petersen.gap(Q(2, 3))
    petersen.determinant(lambda x: 3 * x * (3 * x - 2)**5 * (3 * x - 5)**4)

    heawood = _Case(catalogue, "heawood")
    heawood.uniform(0, -2, Q(-2, 3), Q(-2, 3))
    heawood.determinant(lambda x: 3 * x * (3 * x - 6) * ((3 * x - 3)**2 - 2)**6)

    # Each edge in these fixtures has a tree metric on the two walk supports.
    for name, pairs, h in (
        ("heptagons", {(2, 2): 9, (2, 3): 6, (3, 3): 3}, Q(3, 17)),
        ("path", {(1, 2): 2, (2, 2): 4}, Q(1, 5)),
        ("double_star", {(1, 4): 6, (4, 4): 1}, Q(1, 7)),
    ):
        a = _Case(catalogue, name)
        expected = {}
        for (du, dv), count in pairs.items():
            k = Q(2, du) + Q(2, dv) - 2
            expected[0, 4 - du - dv, min(0, k), k] = count
        a.expect(a.profile == expected and a.h == h, "tree metric and cut")


def check(catalogue):
    """Check only graph families. Additional weighted cases have a separate format."""
    for n in range(3, 9):
        _complete(catalogue, n, f"k{n}", n - 2)
    # Same graph metric as a clique. Only the actual surface faces contribute to F.
    for n, name in ((4, "tetra"), (6, "rp2"), (7, "torus")):
        _complete(catalogue, n, name, 2)
    for d in range(1, 5):
        _cube(catalogue, d)
    for n in (5, 6, 8, 10, 12, 14, 16):
        _cycle(catalogue, n)
    previous = 1
    for m in range(3, 9):
        lo, hi = _barbell(catalogue, m)
        require(hi < previous, "barbell gap must decrease")
        previous = lo
    _exceptional(catalogue)
