#!/usr/bin/env python3
"""Exact scalar certificates and graph witnesses for the F0-D1 fugacity boundary."""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from enum import Enum
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product, zip_longest
from math import comb, factorial, lcm
import sys

sys.dont_write_bytecode = True


class ErrorCode(str, Enum):
    INVALID_POLYNOMIAL = "INVALID_POLYNOMIAL"
    INVALID_INTERVAL = "INVALID_INTERVAL"
    MOBIUS_EMPTY = "MOBIUS_EMPTY"
    MOBIUS_NEGATIVE = "MOBIUS_NEGATIVE"
    NEWTON_MISMATCH = "NEWTON_MISMATCH"
    CERTIFICATE_COVERAGE = "CERTIFICATE_COVERAGE"
    UNREPAIRED_INEQ2 = "UNREPAIRED_INEQ2"
    CUBE_SPLIT = "CUBE_SPLIT"
    CROSSOVER = "CROSSOVER"
    SQUARE_CLIQUE = "SQUARE_CLIQUE"
    INVALID_GRAPH = "INVALID_GRAPH"
    INVALID_DEMAND = "INVALID_DEMAND"
    INVALID_WEIGHT = "INVALID_WEIGHT"
    PARTITION_MISMATCH = "PARTITION_MISMATCH"
    CENSUS_ORBIT = "CENSUS_ORBIT"
    CENSUS_COUNT = "CENSUS_COUNT"
    CENSUS_BOUND = "CENSUS_BOUND"
    CENSUS_DIRECT = "CENSUS_DIRECT"
    NECESSITY_POLYNOMIAL = "NECESSITY_POLYNOMIAL"
    NECESSITY_VALUE = "NECESSITY_VALUE"
    NECESSITY_BRACKET = "NECESSITY_BRACKET"
    UNIT_LOWER_ENDPOINT = "UNIT_LOWER_ENDPOINT"
    UNIT_UPPER_ENDPOINT = "UNIT_UPPER_ENDPOINT"
    TWO_BRANCH_NECESSITY = "TWO_BRANCH_NECESSITY"
    HELPER_DIGEST_DRIFT = "HELPER_DIGEST_DRIFT"
    HARNESS_HARD_ZERO_BROKEN = "HARNESS_HARD_ZERO_BROKEN"
    VERDICT_DRIFT = "VERDICT_DRIFT"
    VERDICT_SCHEMA = "VERDICT_SCHEMA"
    BAD_EQUIVARIANCE = "BAD_EQUIVARIANCE"
    MISSING_EQUIVARIANCE_PERTURB = "MISSING_EQUIVARIANCE_PERTURB"
    VACUOUS_MAX_DROP = "VACUOUS_MAX_DROP"
    DECOY_SURVIVED = "DECOY_SURVIVED"
    BAD_POSITIVE_CONTROL = "BAD_POSITIVE_CONTROL"
    DROPPED_FRAME = "DROPPED_FRAME"
    FLOAT_FORBIDDEN = "FLOAT_FORBIDDEN"
    BARE_ASSERT_DETECTED = "BARE_ASSERT_DETECTED"
    COMPOUND_FALSIFIED_AUDIT_PARSE = "COMPOUND_FALSIFIED_AUDIT_PARSE"
    CS33_NO_INPUT = "CS33_NO_INPUT"
    CLAIM_WITNESS_MISMATCH = "CLAIM_WITNESS_MISMATCH"
    README_INTEGRITY_FAILED = "README_INTEGRITY_FAILED"
    SOURCE_HYGIENE = "SOURCE_HYGIENE"
    FAULT_SUITE_FAILURE = "FAULT_SUITE_FAILURE"


class VerificationError(Exception):
    def __init__(self, message: str, code: ErrorCode) -> None:
        self.message = message
        self.code = code
        super().__init__(f"{code.value}: {message}")


def require(cond: bool, msg: str, code: ErrorCode) -> None:
    if not cond:
        raise VerificationError(msg, code)


class Frames:
    def __init__(self) -> None:
        self._ids: dict[str, set[object]] = defaultdict(set)

    def mark(self, kind: str, label: object) -> None:
        ids = self._ids[kind]
        require(label not in ids, f"duplicate {kind} frame", ErrorCode.DROPPED_FRAME)
        ids.add(label)

    def counts(self) -> dict[str, int]:
        return {kind: len(ids) for kind, ids in sorted(self._ids.items())}


class Poly(tuple):
    """Integer coefficients in ascending order, with zero represented by (0,)."""

    def __new__(cls, coefficients=0):
        values = (coefficients,) if type(coefficients) is int else coefficients
        require(isinstance(values, (tuple, list)) and all(type(v) is int for v in values),
                "integer polynomial coefficients required", ErrorCode.INVALID_POLYNOMIAL)
        end = len(values)
        while end and values[end - 1] == 0:
            end -= 1
        return super().__new__(cls, tuple(values[:end]) or (0,))

    def __add__(self, other):
        return Poly([a + b for a, b in zip_longest(self, Poly(other), fillvalue=0)])

    __radd__ = __add__

    def __neg__(self):
        return Poly([-a for a in self])

    def __sub__(self, other):
        return self + -Poly(other)

    def __rsub__(self, other):
        return Poly(other) + -self

    def __mul__(self, other):
        rhs = Poly(other)
        coefficients = [0] * (len(self) + len(rhs) - 1)
        for i, a in enumerate(self):
            for j, b in enumerate(rhs):
                coefficients[i + j] += a * b
        return Poly(coefficients)

    __rmul__ = __mul__

    def __pow__(self, exponent):
        require(type(exponent) is int and exponent >= 0, "invalid polynomial exponent",
                ErrorCode.INVALID_POLYNOMIAL)
        result = Poly(1)
        for _ in range(exponent):
            result *= self
        return result

    def evaluate(self, value: Q) -> Q:
        result = Q(0)
        for coefficient in reversed(self):
            result = value * result + coefficient
        return result


T = Poly((0, 1))
ONE = Q(1)
SQUARE_TOP = Q(123163, 100000)
CUBE_TOP = Q(6, 5)
SPLIT = Q(11, 10)
BUG_POINT = Q(118, 100)
UNIT_LOW = Q(12167, 10000)
UNIT_HIGH = Q(1225, 1000)
CENSUS_WEIGHT = Q(1069983, 10**6)
CENSUS_BASE = Q(1218, 1000)
# The largest t power in x is 15. For the square-root refined credit, the
# numerator of y has degree at most 16 and the remaining L and Q factors
# add at most 16 degrees. The other clearings have smaller bounds.
REPLAY_DEGREE = 32


def mobius_clear(p: Poly, a: Q, b: Q, *, multiplier: int = 1) -> Poly:
    """Clear by (lcm(a.denominator, b.denominator) * (1 + u))^degree."""
    require(isinstance(a, Q) and isinstance(b, Q) and a < b,
            "Möbius endpoints must be increasing Fractions", ErrorCode.INVALID_INTERVAL)
    require(type(multiplier) is int and multiplier > 0, "clearing scale must be a positive integer",
            ErrorCode.INVALID_INTERVAL)
    scale = multiplier * lcm(a.denominator, b.denominator)
    numerator = Poly((int(scale * a), int(scale * b)))
    denominator = Poly((scale, scale))
    result, power = Poly(p[-1]), Poly(1)
    for coefficient in reversed(p[:-1]):
        power *= denominator
        result = numerator * result + coefficient * power
    return result


def check_mobius(coefficients: tuple[int, ...], label: object) -> None:
    require(bool(coefficients) and any(coefficients), f"zero or empty certificate {label}",
            ErrorCode.MOBIUS_EMPTY)
    require(min(coefficients) >= 0, f"negative Möbius coefficient for {label}",
            ErrorCode.MOBIUS_NEGATIVE)


@dataclass(frozen=True)
class Certificate:
    branch: str
    key: tuple
    polynomial: Poly
    interval: tuple[Q, Q]

    @property
    def label(self) -> tuple:
        return (self.branch, *self.key)


def _w_ring(d: int, c: int, numerator: Poly, denominator: Poly) -> Poly:
    """Numerator of W(d, c) over denominator**c."""
    return sum(comb(d, j) * numerator**j * denominator**(c-j)
               for j in range(min(d, c) + 1))


def _fine_row(c: int, d: int, h: int) -> bool:
    if c == 2:
        return d >= 3 and h <= min(d - 2, 3)
    return (d == 5 and h == 0) or (d == 6 and h <= 1)


def _fixed_cap_polynomials(branch: str):
    unit = branch == "unit"
    ell, q, divisor = (Poly(1), Poly(1), Poly(1)) if unit else (T*T - 1, 2 - T*T, T + 1)
    yield ("large_cap",), T**4*q - q - ell
    yield ("restore2",), 5 - 4*T if unit else 1 + ell*q - T
    if unit:
        yield ("restore0",), 2 - T**3
    for n in range(1, 4):
        yield ("clique", n), (q + n*ell)*q*(T**n - 1) - comb(n, 2)*ell**2

    for d in (2, 3, 4):
        y_num = T**d * (T - 1 if unit else q)

        def s(j: int) -> Poly:
            return q*((T**(d+1) - 1)*divisor + y_num) - j*ell*(divisor - y_num)

        if d == 4:
            yield ("cap1", d, "all"), s(d)
        else:
            yield ("cap1", d, "missing_edge"), s(d)*q + y_num*ell**2
            yield ("cap1", d, "no_loss"), s(d-1)
            if unit:
                den = 2**(d-1)
                exterior = T*(den + 1)*s(d-1) - den*(1 - T*y_num)
            else:
                den = q + ell*q**(d-1)
                exterior = T*den*s(d-1) - ell*q*(divisor - T*y_num)
            yield ("cap1", d, "exterior"), exterior

    for c in (2, 3):
        for d in range(c + 4):
            for h in range(d + 1):
                x = T**(c+d+h)
                fine = _fine_row(c, d, h)
                y_num = T**(d+h) * (T**c - 1 if unit else q*sum(T**j for j in range(c)))
                z_scale = 2**(d-1) if unit and c == 2 and h else 1
                if c == 2 and h and (fine or unit):
                    z_gap = z_scale - y_num if unit else divisor - y_num*q**(d-1)
                    yield ("z", c, d, h), z_gap
                if not fine:
                    gap = ell*q**c*x - (q + ell - q*T**c)*_w_ring(d, c, ell, q)
                    yield ("coarse", c, d, h), gap
                    continue

                losses = []
                for a in range(min(c, d-h) + 1):
                    loss = divisor*_w_ring(h, c-a, ell, q) - y_num*q**(c-a)
                    loss *= z_scale
                    if c == 2 and h and a < 2:
                        power = 0 if unit else c-a-1 + d-1
                        loss -= h*ell*y_num*q**power
                    losses.append(comb(d-h, a)*ell**a*loss)
                for corner in product((0, 1), repeat=len(losses)-1):
                    margin = divisor*q**c*z_scale*x - losses[0]
                    yield ("fine", c, d, h, corner), margin - sum(
                        loss for bit, loss in zip(corner, losses[1:], strict=True) if bit)


def _cube_certificates():
    ell = T**3 - 1
    t3 = T**2 + T + 1
    interval = (ONE, CUBE_TOP)
    yield Certificate("cube", ("restore2",), t3 - T**6, interval)
    for n in range(1, 5):
        yield Certificate("cube", ("clique", n),
                          (1 + n*ell)*(T**n - 1) - comb(n, 2)*ell**2, interval)
    for d in (2, 3, 4):
        slack = (T**(d+1) - 1 - d*ell)*t3 + T**d*(1 + d*ell)
        yield Certificate("cube", ("cap1", d, "all"), slack, interval)
    # Factoring t^2(t-1) in (2′) leaves T3*t^(d+h) - W. Since t>=1,
    # the smallest h for each row suffices for all larger h.
    for d, h in (*((d, 0) for d in range(5)), (5, 1), (5, 0)):
        endpoints = (ONE, SPLIT) if (d, h) == (5, 0) else interval
        w = 1 + d*ell + comb(d, 2)*ell**2
        yield Certificate("cube", ("coarse", 2, d, h), t3*T**(d+h) - w, endpoints)
    yield Certificate("cube", ("split_y", 2, 5, 0), T**5*(T + 1) - t3, (SPLIT, CUBE_TOP))


@lru_cache(maxsize=1)
def certificates() -> tuple[Certificate, ...]:
    square = tuple(Certificate("square", key, p, (ONE, SQUARE_TOP))
                   for key, p in _fixed_cap_polynomials("square"))
    unit = tuple(Certificate("unit", key, p, (UNIT_LOW, UNIT_HIGH))
                 for key, p in _fixed_cap_polynomials("unit"))
    return square + tuple(_cube_certificates()) + unit


def _scalar_margin(branch: str, key: tuple, t: Q) -> Q:
    """Evaluate the proof inequalities directly, then apply their positive clearings."""
    kind, *args = key
    q = 2 - t*t if branch == "square" else ONE
    ell = {"square": (t*t - 1) / q, "cube": t**3 - 1, "unit": ONE}[branch]
    divisor = t + 1 if branch == "square" else t*t + t + 1 if branch == "cube" else ONE

    def w(d: int, c: int) -> Q:
        return sum((comb(d, j) * ell**j for j in range(c+1)), Q(0))

    def y(c: int, d: int, h: int) -> Q:
        if ell:
            return t**(d+h) * (t**c - 1) / ell
        return Q(c, 2 if branch == "square" else 3)

    if kind == "large_cap":
        return q*(t**4 - 1 - ell)
    if kind == "restore0":
        return 1 + ell - t**3
    if kind == "restore2":
        if branch == "cube":
            return (1 + ell/(1+ell)**2 - t)*t**6/(t-1) if t != 1 else Q(2)
        return (4 if branch == "unit" else 1)*(1 + ell/(1+ell)**2 - t)
    if kind == "clique":
        n, = args
        return q*q*((1 + n*ell)*t**n - (1 + n*ell + comb(n, 2)*ell**2))
    if kind == "cap1":
        d, case = args
        credit = y(1, d, 0)

        def s(j: int) -> Q:
            return t**(1+d) + credit - 1 - j*ell*(1-credit)

        if case == "all":
            return q*divisor*s(d)
        if case == "missing_edge":
            return q*q*divisor*(s(d) + credit*ell**2)
        if case == "no_loss":
            return q*divisor*s(d-1)
        density = 1 + ell/(1+ell)**(d-1)
        cleared = Q(2)**(d-1) if branch == "unit" else q*q*divisor
        return cleared*t*(density*s(d-1) - ell*(1/t - credit))

    c, d, h = args[:3]
    x = t**(c+d+h)
    if kind == "coarse":
        if branch == "cube":
            return ((ell*x - (1 + ell - t**c)*w(d, c))/(t*t*(t-1))
                    if t != 1 else Q(2))
        return q**(c+1)*(ell*x - (1 + ell - t**c)*w(d, c))
    credit = y(c, d, h)
    if kind == "split_y":
        return divisor*(credit - 1)
    z = credit/(1+ell)**(d-1) if c == 2 and h else Q(0)
    scale = 2**(d-1) if branch == "unit" and c == 2 and h else 1
    if kind == "z":
        return divisor*scale*(1-z)
    corner = args[3]
    costs = sum(comb(d-h, a)*ell**a*(w(h, c-a) - credit - (h*ell*z if a < 2 else 0))
                for a, include in enumerate((1, *corner)) if include)
    return divisor*q**c*scale*(x-costs)


def newton_coefficients(nodes: tuple[Q, ...], values: tuple[Q, ...]) -> tuple[Q, ...]:
    """Convert exact divided differences to monomial coefficients."""
    require(bool(nodes) and len(nodes) == len(values) and len(set(nodes)) == len(nodes)
            and all(isinstance(x, Q) for x in (*nodes, *values)),
            "Newton interpolation requires distinct rational nodes and one value per node",
            ErrorCode.NEWTON_MISMATCH)
    differences = list(values)
    for order in range(1, len(nodes)):
        for i in range(len(nodes)-1, order-1, -1):
            differences[i] = (differences[i] - differences[i-1]) / (nodes[i] - nodes[i-order])
    coefficients = [differences[-1]]
    for i in range(len(nodes)-2, -1, -1):
        root = nodes[i]
        coefficients = [differences[i] - root*coefficients[0],
                        *(left - root*right for left, right in zip(coefficients, coefficients[1:])),
                        coefficients[-1]]
    return tuple(coefficients)


def replay_certificate(cert: Certificate, expected: Poly) -> None:
    a, b = cert.interval
    degree = len(cert.polynomial) - 1
    require(degree <= REPLAY_DEGREE, f"replay degree exceeded by {cert.label}", ErrorCode.NEWTON_MISMATCH)
    scale = lcm(a.denominator, b.denominator)
    nodes = tuple(Q(j) for j in range(REPLAY_DEGREE + 1))
    # More nodes than the analytical degree bound also detect a wrong ring degree.
    values = tuple(_scalar_margin(cert.branch, cert.key, (a+b*u)/(1+u)) * (scale*(1+u))**degree
                   for u in nodes)
    observed = newton_coefficients(nodes, values)
    padded = tuple(expected) + (0,) * (len(nodes) - len(expected))
    require(observed == padded, f"Newton coefficients disagree for {cert.label}", ErrorCode.NEWTON_MISMATCH)
    check_mobius(observed, cert.label)


def certify(cert: Certificate, frames: Frames, *, replay: bool = True) -> Poly:
    coeffs = mobius_clear(cert.polynomial, *cert.interval)
    check_mobius(coeffs, cert.label)
    frames.mark(f"{cert.branch}_mobius", cert.key)
    if replay:
        replay_certificate(cert, coeffs)
        frames.mark(f"{cert.branch}_newton", cert.key)
    return coeffs


def check_certificate_coverage(rows: tuple[Certificate, ...]) -> None:
    all_rows = {(c, d, h) for c in (2, 3) for d in range(c+4) for h in range(d+1)}
    require(len({cert.label for cert in rows}) == len(rows), "repeated scalar certificate",
            ErrorCode.CERTIFICATE_COVERAGE)
    for branch, interval in (("square", (ONE, SQUARE_TOP)), ("unit", (UNIT_LOW, UNIT_HIGH))):
        local = [cert for cert in rows if cert.branch == branch]
        coarse = {cert.key[1:] for cert in local if cert.key[0] == "coarse"}
        fine = defaultdict(set)
        for cert in local:
            if cert.key[0] == "fine":
                fine[cert.key[1:4]].add(cert.key[4])
        require(len(coarse) == 37 and len(fine) == 12 and coarse.isdisjoint(fine)
                and coarse | fine.keys() == all_rows and all(cert.interval == interval for cert in local),
                f"{branch} case count or interval drift", ErrorCode.CERTIFICATE_COVERAGE)
        for (c, d, h), corners in fine.items():
            require(corners == set(product((0, 1), repeat=min(c, d-h))),
                    f"{branch} refined proof misses a corner", ErrorCode.CERTIFICATE_COVERAGE)
        z_rows = {("z", c, d, h) for c, d, h in (all_rows if branch == "unit" else fine)
                  if c == 2 and h}
        scalar_keys = {("large_cap",), ("restore2",), *(("clique", n) for n in range(1, 4)),
                       ("cap1", 4, "all"), *(("cap1", d, case) for d in (2, 3)
                                             for case in ("missing_edge", "no_loss", "exterior"))}
        if branch == "unit":
            scalar_keys.add(("restore0",))
        require({cert.key for cert in local if cert.key[0] not in {"coarse", "fine"}}
                == z_rows | scalar_keys, f"{branch} auxiliary certificate inventory drift",
                ErrorCode.CERTIFICATE_COVERAGE)
    cube = {cert.key: cert.interval for cert in rows if cert.branch == "cube"}
    left, right = ("coarse", 2, 5, 0), ("split_y", 2, 5, 0)
    require(cube.get(left) == (ONE, SPLIT) and cube.get(right) == (SPLIT, CUBE_TOP),
            "cube-root split must meet at 11/10", ErrorCode.CUBE_SPLIT)
    cube_keys = {("restore2",), *(("clique", n) for n in range(1, 5)),
                 *(("cap1", d, "all") for d in (2, 3, 4)),
                 *(("coarse", 2, d, 0) for d in range(5)), ("coarse", 2, 5, 1)}
    require({key: interval for key, interval in cube.items() if key not in {left, right}}
            == dict.fromkeys(cube_keys, (ONE, CUBE_TOP))
            and all(cert.branch in {"square", "cube", "unit"} for cert in rows),
            "cube-root certificate inventory drift", ErrorCode.CERTIFICATE_COVERAGE)


def cube_bug_margins(t: Q) -> tuple[Q, Q, Q]:
    ell = t**3 - 1
    w = 1 + 5*ell + 10*ell*ell
    x = t**7
    cost = (1 + ell - t*t)*w
    return x - cost, ell*x - cost, (t*t + t + 1)*t**5 - w


def check_bug_regression(t: Q = BUG_POINT) -> tuple[Q, Q, Q]:
    buggy, repaired, reduced = cube_bug_margins(t)
    require(SPLIT < t < CUBE_TOP and buggy > 0 and repaired == t*t*(t-1)*reduced
            and repaired < 0 and reduced < 0, "missing dropped-lambda counterexample",
            ErrorCode.UNREPAIRED_INEQ2)
    return buggy, repaired, reduced


def check_crossover(cube_top: Q = CUBE_TOP, square_top: Q = SQUARE_TOP) -> str:
    low, high = Q(1, 2), cube_top**3 - 1
    # The difference divided by lambda cubed is strictly increasing for lambda > 0.
    # Its sign decides which branch of the minimum is active.
    require(high == Q(91, 125) and (1+high)**5 > (1+2*high)**3
            and (1+low)**5 < (1+2*low)**3
            and (1+2*Q(1069984, 10**6)) < square_top**2*(1+Q(1069984, 10**6))
            and square_top**2 < 2, "crossover or branch coverage lost", ErrorCode.CROSSOVER)
    return "crossover"


def check_square_clique(polynomial: Poly = Poly((0, 2, 5, 0, -6))) -> str:
    ell = T
    gap = (1 + 4*ell)*(1 + 2*ell)**2 - (1 + 4*ell + 6*ell**2)*(1 + ell)**2
    require(gap == polynomial and polynomial == ell*(2 + 5*ell - 6*ell**3),
            "square-root K4 must use the exact cubic hypothesis", ErrorCode.SQUARE_CLIQUE)
    return "square_K4"


@lru_cache(maxsize=None)
def edge_slots(n: int) -> tuple[tuple[int, int], ...]:
    return tuple(combinations(range(n), 2))


@dataclass(frozen=True)
class Graph:
    n: int
    edges: int

    def __post_init__(self) -> None:
        require(type(self.n) is int and self.n >= 0 and type(self.edges) is int
                and self.edges >= 0 and self.edges.bit_length() <= self.n*(self.n-1)//2,
                "invalid simple-graph edge mask", ErrorCode.INVALID_GRAPH)

    @classmethod
    def from_edges(cls, n: int, edges: tuple[tuple[int, int], ...]) -> Graph:
        require(type(n) is int and n >= 0, "invalid vertex count", ErrorCode.INVALID_GRAPH)
        index = {edge: i for i, edge in enumerate(edge_slots(n))}
        mask = 0
        for u, v in edges:
            edge = tuple(sorted((u, v)))
            require(edge in index and not (mask >> index[edge] & 1),
                    "edge is invalid or repeated", ErrorCode.INVALID_GRAPH)
            mask |= 1 << index[edge]
        return cls(n, mask)

    def edge_list(self) -> tuple[tuple[int, int], ...]:
        return tuple(edge for i, edge in enumerate(edge_slots(self.n)) if self.edges >> i & 1)

    def adjacency(self) -> tuple[int, ...]:
        neighbors = [0] * self.n
        for u, v in self.edge_list():
            neighbors[u] |= 1 << v
            neighbors[v] |= 1 << u
        return tuple(neighbors)

    def relabel(self, order: tuple[int, ...]) -> Graph:
        require(len(order) == self.n and set(order) == set(range(self.n)),
                "invalid vertex permutation", ErrorCode.INVALID_GRAPH)
        return Graph.from_edges(self.n, tuple((order[u], order[v]) for u, v in self.edge_list()))


def caps(graph: Graph, demands: tuple[int, ...]) -> tuple[int, ...]:
    require(len(demands) == graph.n and all(type(r) is int and 0 <= r <= 3 for r in demands),
            "demands must be integers in 0..3, one per vertex", ErrorCode.INVALID_DEMAND)
    return tuple(neighbors.bit_count() - r for neighbors, r in zip(graph.adjacency(), demands, strict=True))


def selected(mask: int):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def subset_histograms(graph: Graph, demands: tuple[int, ...]) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """Directly enumerate every subset, including the empty set."""
    limits = caps(graph, demands)
    neighbors = graph.adjacency()
    f, independent = [0]*(graph.n+1), [0]*(graph.n+1)
    for mask in range(1 << graph.n):
        degrees = tuple((v, (neighbors[v] & mask).bit_count()) for v in selected(mask))
        size = mask.bit_count()
        if all(degree <= limits[v] for v, degree in degrees):
            f[size] += 1
        if all(degree == 0 for _, degree in degrees):
            independent[size] += 1
    return tuple(f), tuple(independent)


def partition_functions(graph: Graph, demands: tuple[int, ...], ell: Q) -> tuple[Q, Q]:
    code = ErrorCode.FLOAT_FORBIDDEN if isinstance(ell, float) else ErrorCode.INVALID_WEIGHT
    require(type(ell) in (Q, int) and ell > 0, "fugacity must be positive and exact", code)
    weight = Q(ell)
    f, independent = subset_histograms(graph, demands)
    return Poly(f).evaluate(weight), Poly(independent).evaluate(weight)


def check_partition(graph: Graph, demands: tuple[int, ...], ell: Q,
                    expected: tuple[Q, Q]) -> tuple[Q, Q]:
    result = partition_functions(graph, demands, ell)
    require(result == expected, "partition functions differ from the witness", ErrorCode.PARTITION_MISMATCH)
    return result


K4 = Graph.from_edges(4, edge_slots(4))
K2 = Graph.from_edges(2, ((0, 1),))
K1 = Graph(1, 0)
NECESSITY_GRAPH = Graph.from_edges(8, edge_slots(4) + ((4, 5), (6, 7)))
NECESSITY_DEMANDS = (2, 2, 2, 2, 1, 3, 1, 3)


@dataclass(frozen=True)
class NecessityWitness:
    graph: Graph = NECESSITY_GRAPH
    demands: tuple[int, ...] = NECESSITY_DEMANDS
    polynomial: Poly = Poly((0, -2, -5, 0, 6))
    value: Q = Q(13803, 50000000)
    bracket: tuple[Q, Q] = (CENSUS_WEIGHT, Q(1069984, 10**6))


@dataclass(frozen=True)
class MobiusCertWitness:
    rows: tuple[Certificate, ...]


@dataclass(frozen=True)
class UnitIntervalWitness:
    rows: tuple[Certificate, ...]
    bracket: tuple[Q, Q] = (UNIT_LOW, UNIT_HIGH)
    lower_demands: tuple[int, ...] = (2, 2, 2, 2)
    upper_demands: tuple[int, ...] = (1, 3)


@dataclass(frozen=True)
class TwoBranchWitness:
    weight: Q = Q(1, 2)
    isolated_demand: tuple[int, ...] = (3,)
    edge_demand: tuple[int, ...] = (1, 3)


CENSUS_LABELLED = (4, 29, 396, 9158, 326948)
CENSUS_CLASSES = (1, 2, 4, 11, 34)
CENSUS_GRAPHS = (1, 2, 8, 64, 1024)


@dataclass(frozen=True)
class CensusWitness:
    labelled: tuple[int, ...] = CENSUS_LABELLED
    classes: tuple[int, ...] = CENSUS_CLASSES
    graphs: tuple[int, ...] = CENSUS_GRAPHS
    weight: Q = CENSUS_WEIGHT
    base: Q = CENSUS_BASE


def verify_necessity(witness: NecessityWitness, frames: Frames) -> tuple[Q, ...]:
    graph, r = witness.graph, witness.demands
    require(graph.n == 8 and sum(caps(graph, r)) == 0, "necessity graph must have order 8 and S=0",
            ErrorCode.NECESSITY_POLYNOMIAL)
    f_hist, i_hist = subset_histograms(graph, r)
    require(not any(f_hist[5:] + i_hist[5:]) and witness.polynomial == T*(6*T**3 - 5*T - 2),
            "necessity polynomials must have degree at most four and the asserted difference",
            ErrorCode.NECESSITY_POLYNOMIAL)
    points = (Q(1, 2), Q(3, 4), Q(1), Q(107, 100), Q(2))
    for ell in points:
        f, independent = partition_functions(graph, r, ell)
        require(f-independent == witness.polynomial.evaluate(ell),
                "graph partition difference disagrees with cubic witness", ErrorCode.NECESSITY_POLYNOMIAL)
        frames.mark("necessity_polynomial", ell)
    value = witness.polynomial.evaluate(Q(107, 100))
    require(value == witness.value == Q(13803, 50000000),
            "wrong exact obstruction at 107/100", ErrorCode.NECESSITY_VALUE)
    frames.mark("necessity_endpoint", "obstruction")
    low, high = witness.bracket
    # At positive lambda the cubic's sign is that of 6*lambda^2 - 5 - 2/lambda,
    # which is strictly increasing, so this bracket isolates the positive root.
    lower, upper = witness.polynomial.evaluate(low), witness.polynomial.evaluate(high)
    require((low, high) == (CENSUS_WEIGHT, Q(1069984, 10**6)) and lower < 0 < upper,
            "cubic root bracket drift", ErrorCode.NECESSITY_BRACKET)
    frames.mark("necessity_endpoint", "root_bracket")
    return value, lower, upper


def verify_unit_endpoints(witness: UnitIntervalWitness, frames: Frames) -> tuple[tuple[Q, int], ...]:
    a, b = witness.bracket
    f4, i4 = partition_functions(K4, witness.lower_demands, ONE)
    s4 = sum(caps(K4, witness.lower_demands))
    require((f4/i4, s4) == (Q(11, 5), 4) and 1 < a and 5*a**4 < 11,
            "K4 lower endpoint or outward rounding is wrong", ErrorCode.UNIT_LOWER_ENDPOINT)
    frames.mark("unit_endpoint", "K4")
    f2, i2 = partition_functions(K2, witness.upper_demands, ONE)
    s2 = sum(caps(K2, witness.upper_demands))
    # K4 needs t^4 >= 11/5 and degree-one restoration needs t^2 <= 3/2.
    # The two exact endpoint conditions close these cases inside the wider bracket.
    require((f2/i2, s2) == (Q(2, 3), -2) and 2*b*b > 3 and Q(11, 5) < Q(3, 2)**2,
            "K2 upper endpoint or outward rounding is wrong", ErrorCode.UNIT_UPPER_ENDPOINT)
    frames.mark("unit_endpoint", "K2")
    return (f4/i4, s4), (f2/i2, s2)


def verify_two_branch(witness: TwoBranchWitness, frames: Frames) -> tuple[Q, ...]:
    ell = witness.weight
    f1, i1 = partition_functions(K1, witness.isolated_demand, ell)
    f2, i2 = partition_functions(K2, witness.edge_demand, ell)
    require(ell == Q(1, 2) and sum(caps(K1, witness.isolated_demand)) == -3
            and sum(caps(K2, witness.edge_demand)) == -2 and f1 == 1 and f2 == 1 + ell
            and i1 == 1 + ell and i2 == 1 + 2*ell,
            "isolated demand-three or mixed-demand edge witness changed", ErrorCode.TWO_BRANCH_NECESSITY)
    # Raise both candidate bases to the sixth power to compare them without radicals.
    square, cube = (i2/i1)**3, i1**2
    high = Q(91, 125)
    ef, ei = partition_functions(K2, witness.edge_demand, high)
    vf, vi = partition_functions(K1, witness.isolated_demand, high)
    require(square == Q(4, 3)**3 > cube == Q(3, 2)**2 and (ei/ef)**3 < (vi/vf)**2,
            "the two different active rate constraints were not both witnessed",
            ErrorCode.TWO_BRANCH_NECESSITY)
    frames.mark("two_branch", "isolated")
    frames.mark("two_branch", "mixed_edge")
    return square, cube, (ei/ef)**3, (vi/vf)**2


@lru_cache(maxsize=None)
def _edge_permutations(n: int) -> tuple[tuple[int, ...], ...]:
    edges = edge_slots(n)
    index = {edge: i for i, edge in enumerate(edges)}
    return tuple(tuple(1 << index[tuple(sorted((order[u], order[v])))] for u, v in edges)
                 for order in permutations(range(n)))


def graph_orbits(n: int):
    """Partition all edge masks by their vertex permutation orbits."""
    maps = _edge_permutations(n)
    seen = set()
    for mask in range(1 << len(edge_slots(n))):
        if mask in seen:
            continue
        bits = tuple(selected(mask))
        images = [sum(mapping[i] for i in bits) for mapping in maps]
        orbit = set(images)
        aut = images.count(mask)
        require(aut > 0 and len(orbit)*aut == factorial(n) and orbit.isdisjoint(seen),
                f"orbit-stabilizer failure at {n}:{mask}", ErrorCode.CENSUS_ORBIT)
        seen.update(orbit)
        yield Graph(n, mask), len(orbit)
    require(len(seen) == 1 << len(edge_slots(n)), "graph orbit omitted a labelled graph",
            ErrorCode.CENSUS_ORBIT)


def _subset_masks(graph: Graph):
    """Encode allowed subsets as bits and group them by cardinality."""
    adj = graph.adjacency()
    allowed = [[0]*4 for _ in adj]
    sizes = [0]*(graph.n+1)
    independent = 0
    for subset in range(1 << graph.n):
        bit = 1 << subset
        sizes[subset.bit_count()] |= bit
        if all(not (adj[v] & subset) for v in selected(subset)):
            independent |= bit
        for v, neighbors in enumerate(adj):
            limit = (neighbors & ~subset).bit_count() if (subset >> v) & 1 else 3
            for demand in range(min(3, limit) + 1):
                allowed[v][demand] |= bit
    return allowed, sizes, independent, tuple(row.bit_count() for row in adj)


def _check_census_pair(f: int, independent: int, f1: int, i1: int,
                       power_n: int, power_p: int, label: object) -> None:
    require(f <= independent and f1*power_n <= power_p*i1,
            f"census inequality fails for {label}", ErrorCode.CENSUS_BOUND)


def _compressed_order(n: int, weight: Q, base: Q, frames: Frames) -> tuple[int, int, int]:
    num, den = weight.as_integer_ratio()
    bnum, bden = base.as_integer_ratio()
    demand_rows = tuple((r, sum(r)) for r in product(range(4), repeat=n))
    scaled = tuple(num**j * den**(n-j) for j in range(n+1))
    # After clearing t^N and t^P, remove their common factors. S=P-N<=0.
    powers = tuple((bnum**k, bden**k) for k in range(3*n+1))
    labelled = classes = graphs = 0
    for graph, multiplicity in graph_orbits(n):
        classes += 1
        graphs += multiplicity
        allowed, sizes, independent, degrees = _subset_masks(graph)
        i = sum((independent & size).bit_count()*w for size, w in zip(sizes, scaled, strict=True))
        i1 = independent.bit_count()
        total_degree = 2*graph.edges.bit_count()
        require(sum(degrees) == total_degree, "edge mask and degree sum differ", ErrorCode.CENSUS_ORBIT)
        frames.mark("census_orbit", (n, graph.edges))
        for demands, total_demand in demand_rows:
            if total_demand < total_degree:
                continue
            admissible = (1 << (1 << n)) - 1
            for choices, demand in zip(allowed, demands, strict=True):
                admissible &= choices[demand]
            f = sum((admissible & size).bit_count()*w for size, w in zip(sizes, scaled, strict=True))
            pow_n, pow_p = powers[total_demand - total_degree]
            label = (n, graph.edges, demands)
            _check_census_pair(f, i, admissible.bit_count(), i1, pow_n, pow_p, label)
            frames.mark("census_representative", label)
            labelled += multiplicity
    return labelled, classes, graphs


def _direct_order(n: int, weight: Q, base: Q, frames: Frames) -> int:
    """Use every labelled graph and scan its admissible subsets directly."""
    num, den = weight.as_integer_ratio()
    bn, bd = base.as_integer_ratio()
    terms = tuple(num**mask.bit_count() * den**(n-mask.bit_count()) for mask in range(1 << n))
    bp = tuple(bn**k for k in range(3*n+1))
    bq = tuple(bd**k for k in range(3*n+1))
    count = 0
    for edge_mask in range(1 << len(edge_slots(n))):
        graph = Graph(n, edge_mask)
        adj = graph.adjacency()
        degrees = tuple(row.bit_count() for row in adj)
        subset_tests = []
        i = i1 = 0
        for subset, term in enumerate(terms):
            local = tuple((v, (adj[v] & subset).bit_count()) for v in selected(subset))
            if all(degree == 0 for _, degree in local):
                i += term
                i1 += 1
            subset_tests.append((tuple((v, degrees[v]-degree) for v, degree in local), term))
        for demands in product(range(4), repeat=n):
            limits = tuple(degree - r for degree, r in zip(degrees, demands, strict=True))
            positive = sum(cap for cap in limits if cap > 0)
            negative = -sum(cap for cap in limits if cap < 0)
            if positive > negative:
                continue
            f = f1 = 0
            for test, term in subset_tests:
                if all(demands[v] <= limit for v, limit in test):
                    f += term
                    f1 += 1
            label = (n, edge_mask, demands)
            _check_census_pair(f, i, f1, i1, bp[negative]*bq[positive],
                               bp[positive]*bq[negative], label)
            frames.mark("census_direct", label)
            count += 1
    return count


def check_census_counts(observed: tuple[int, ...], expected: tuple[int, ...]) -> None:
    require(observed == expected == CENSUS_LABELLED and sum(observed) == 336535,
            "labelled census counts changed", ErrorCode.CENSUS_COUNT)


def check_direct_counts(observed: tuple[int, ...], compressed: tuple[int, ...]) -> None:
    require(observed == compressed[:4] and sum(observed) == 9587,
            "labelled scan disagrees with orbit-compressed counts", ErrorCode.CENSUS_DIRECT)


def verify_census(witness: CensusWitness, frames: Frames) -> dict:
    weight, base = witness.weight, witness.base
    require(weight == CENSUS_WEIGHT and base == CENSUS_BASE and 5*base**4 > 11 and 2*base**2 < 3,
            "census fugacity or interior unit base drift", ErrorCode.INVALID_WEIGHT)
    rows = tuple(_compressed_order(n, weight, base, frames) for n in range(1, 6))
    counts, classes, graphs = (tuple(column) for column in zip(*rows, strict=True))
    require(classes == witness.classes == CENSUS_CLASSES and graphs == witness.graphs == CENSUS_GRAPHS,
            "isomorphism classes or orbit sizes do not cover labelled graphs", ErrorCode.CENSUS_ORBIT)
    check_census_counts(counts, witness.labelled)
    direct = tuple(_direct_order(n, weight, base, frames) for n in range(1, 5))
    check_direct_counts(direct, counts)
    return {"labelled": counts, "classes": classes, "graphs": graphs, "direct": direct, "total": sum(counts)}


class Claim(str, Enum):
    NECESSITY = "necessity"
    MOBIUS = "mobius"
    UNIT_INTERVAL = "unit_interval"
    TWO_BRANCH = "two_branch"
    CENSUS = "census"


def verify_mobius(witness: MobiusCertWitness, frames: Frames):
    check_certificate_coverage(witness.rows)
    frames.mark("branch", check_crossover())
    frames.mark("branch", check_square_clique())
    regression = check_bug_regression()
    require(len(regression) == 3 and regression[0] > 0 > regression[1] and regression[2] < 0,
            "missing repaired (2') regression witness", ErrorCode.UNREPAIRED_INEQ2)
    frames.mark("branch", "repaired_2prime_regression")
    for cert in witness.rows:
        if cert.branch != "unit":
            certify(cert, frames)
    return regression


def verify_unit(witness: UnitIntervalWitness, frames: Frames):
    check_certificate_coverage(witness.rows)
    endpoints = verify_unit_endpoints(witness, frames)
    require(witness.bracket == (UNIT_LOW, UNIT_HIGH), "unit certificate bracket drift",
            ErrorCode.INVALID_INTERVAL)
    for cert in witness.rows:
        if cert.branch == "unit":
            certify(cert, frames)
    return endpoints


_DISPATCH = {
    Claim.NECESSITY: (NecessityWitness, verify_necessity),
    Claim.MOBIUS: (MobiusCertWitness, verify_mobius),
    Claim.UNIT_INTERVAL: (UnitIntervalWitness, verify_unit),
    Claim.TWO_BRANCH: (TwoBranchWitness, verify_two_branch),
    Claim.CENSUS: (CensusWitness, verify_census),
}


def verify_claim(claim: Claim, witness: object, frames: Frames):
    handler = _DISPATCH.get(claim) if isinstance(claim, Claim) else None
    require(handler is not None and type(witness) is handler[0],
            f"witness {type(witness).__name__} does not match claim {claim}", ErrorCode.CLAIM_WITNESS_MISMATCH)
    return handler[1](witness, frames)


def witnesses() -> dict[Claim, object]:
    rows = certificates()
    return {
        Claim.NECESSITY: NecessityWitness(),
        Claim.MOBIUS: MobiusCertWitness(rows),
        Claim.UNIT_INTERVAL: UnitIntervalWitness(rows),
        Claim.TWO_BRANCH: TwoBranchWitness(),
        Claim.CENSUS: CensusWitness(),
    }
