"""Exhaustive graph separation identities and exact clique reconstruction."""

from __future__ import annotations

from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import lcm, prod
from operator import itemgetter
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from inference import Model


def _subsets(vertices, minimum=1):
    for size in range(minimum, len(vertices) + 1):
        yield from combinations(vertices, size)


def _separations(n, edges):
    """Enumerate each unordered nonempty A,B separated by C, allowing hidden nodes."""
    graph = [set() for _ in range(n)]
    for i, j in edges:
        graph[i].add(j)
        graph[j].add(i)
    for c in _subsets(range(n), minimum=0):
        free = set(range(n)).difference(c)
        for a in _subsets(sorted(free)):
            reached = set(a)
            fringe = list(a)
            while fringe:
                for vertex in (graph[fringe.pop()] & free) - reached:
                    reached.add(vertex)
                    fringe.append(vertex)
            for b in _subsets(sorted(free - reached)):
                if a < b:
                    yield a, b, c


def _identities(n, edges, table):
    # Clear denominators once. The common factor cancels in each degree-two identity.
    scale = lcm(*(v.denominator for v in table.values()))
    weights = {row: v.numerator * (scale // v.denominator) for row, v in table.items()}

    def projection(parent, axes):
        indices = tuple(parent.index(i) for i in axes)
        if not indices:
            return lambda row: ()
        if len(indices) == 1:
            return lambda row: (row[indices[0]],)
        return itemgetter(*indices)

    @cache
    def marginal(axes):
        # Keep a single axis order per subset, even for different separations.
        select = projection(tuple(range(n)), axes)
        result = {}
        for row, weight in weights.items():
            key = select(row)
            result[key] = result.get(key, 0) + weight
        return result

    def lookup(parent, axes):
        columns = tuple(sorted(axes))
        select = projection(parent, columns)
        values = marginal(columns)
        return lambda row: values[select(row)]

    separations = pairs = checked = null_cells = 0
    for a, b, c in _separations(n, edges):
        separations += 1
        if len(a) == len(b) == 1 and len(c) == n - 2:
            pairs += 1
        axes = tuple(sorted(a + b + c))
        ac, bc, context = lookup(axes, a + c), lookup(axes, b + c), lookup(axes, c)
        for row, joint in marginal(axes).items():
            mass = context(row)
            if mass == 0:
                null_cells += 1
                continue
            if joint * mass != ac(row) * bc(row):
                raise ValueError(f"conditional independence failed for {a}, {b} given {c}")
            checked += 1
    marginal.cache_clear()
    if pairs != n * (n - 1) // 2 - len(edges):
        raise ArithmeticError("incomplete pairwise Markov checks")
    return {
        "separations": separations,
        "pairwise_separations": pairs,
        "identities": checked,
        "null_context_cells": null_cells,
        "residual": Fraction(0),
    }


def _recover(names, edges, table):
    """Multiplicative Möbius inversion anchored at level zero of each variable."""
    ratios = table.copy()
    for i in range(len(names)):
        for row in ratios:
            if row[i]:
                baseline = row[:i] + (0,) + row[i + 1:]
                ratios[row] /= ratios[baseline]

    interactions = []
    noncliques = 0
    for row, ratio in ratios.items():
        scope = tuple(i for i, value in enumerate(row) if value)
        if not all(pair in edges for pair in combinations(scope, 2)):
            noncliques += 1
            if ratio != 1:
                raise ValueError(f"non-unit interaction outside a clique at {row}")
            continue
        interactions.append({
            "scope": [names[i] for i in scope],
            "levels": [row[i] for i in scope],
            "ratio": ratio,
        })

    # Each interaction equals one except at its indicated combination of levels.
    for row, probability in table.items():
        state = dict(zip(names, row, strict=True))
        reconstructed = prod(
            term["ratio"] for term in interactions
            if [state[x] for x in term["scope"]] == term["levels"]
        )
        if reconstructed != probability:
            raise ArithmeticError(f"clique reconstruction failed at {row}")
    return {"interactions": interactions, "nonclique_checks": noncliques}


def from_joint(cards, edges, weights) -> dict:
    """Test a positive table supplied without factors, last axis varying fastest."""
    names = tuple(cards)
    if not names or any(type(x) is not str or not x for x in names):
        raise ValueError("expected nonempty variable names")
    if any(type(c) is not int or c < 1 for c in cards.values()):
        raise ValueError("expected positive cardinalities")
    graph = set()
    for x, y in edges:
        if x not in cards or y not in cards or x == y:
            raise ValueError("invalid edge")
        i, j = names.index(x), names.index(y)
        graph.add((min(i, j), max(i, j)))
    states = product(*(range(c) for c in cards.values()))
    raw = dict(zip(states, weights, strict=True))
    if any(type(v) not in (int, Fraction) or v <= 0 for v in raw.values()):
        raise ValueError("expected strictly positive rational weights")
    z = sum(raw.values(), Fraction(0))
    table = {x: v / z for x, v in raw.items()}
    return {
        "variables": list(names),
        "edges": [[names[i], names[j]] for i, j in sorted(graph)],
        "states": len(raw),
        "partition": z,
        **_identities(len(names), graph, table),
        **_recover(names, graph, table),
    }


def certify(model: Model) -> dict:
    """Forget the factor parameterization after computing the joint and primal graph."""
    if any(v <= 0 for f in model.factors for v in f.values):
        raise ValueError("strictly positive factors required")
    edges = (pair for f in model.factors for pair in combinations(f.scope, 2))
    weights = []
    for row in product(*(range(c) for c in model.cards.values())):
        state = dict(zip(model.cards, row, strict=True))
        weights.append(prod(f.at(model.cards, state) for f in model.factors))
    return from_joint(model.cards, edges, weights)


def obstruction() -> dict:
    """Uniform A=B=u, C=v, D=u xor v on the cycle A-B-C-D-A."""
    names = "ABCD"
    edges = {(0, 1), (1, 2), (2, 3), (0, 3)}
    support = [(u, u, v, u ^ v) for u, v in product(range(2), repeat=2)]
    table = {x: Fraction(int(x in support), 4) for x in product(range(2), repeat=4)}
    identities = _identities(len(names), edges, table)
    # Every edge is maximal. A product positive at the four support states
    # must be positive at any state assembled from their edge projections.
    forbidden = (0, 0, 0, 1)
    if table[forbidden] != 0 or sum(table.values()) != 1:
        raise ArithmeticError("invalid support witness")
    projections = []
    for i, j in sorted(edges):
        source = next((x for x in support if (x[i], x[j]) == (forbidden[i], forbidden[j])), None)
        if source is None or table[source] <= 0:
            raise ArithmeticError("missing positive edge projection")
        projections.append({"edge": [names[i], names[j]], "source": list(source)})
    return {
        "variables": list(names),
        "support": [list(x) for x in support],
        "atom_probability": Fraction(1, 4),
        "forbidden": list(forbidden),
        "projections": projections,
        **identities,
    }
