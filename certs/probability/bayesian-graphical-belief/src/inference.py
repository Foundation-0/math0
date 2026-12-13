"""Exact finite inference. The last coordinate of every flat table varies fastest."""

from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import prod
from types import MappingProxyType


def _names(scope):
    names = tuple(scope)
    if any(type(v) is not str or not v for v in names) or len(set(names)) != len(names):
        raise ValueError("expected distinct nonempty variable names")
    return names


def _size(cards, scope):
    return prod(cards[v] for v in scope)


def _states(cards, scope):
    return product(*(range(cards[v]) for v in scope))


def _index(cards, scope, assignment):
    index = 0
    for v in scope:
        x = assignment[v]
        if type(x) is not int or not 0 <= x < cards[v]:
            raise ValueError(f"invalid state for {v}")
        index = index * cards[v] + x
    return index


@dataclass(frozen=True, slots=True)
class Factor:
    """Dense, nonnegative rational potential. The empty scope has one entry."""

    scope: tuple[str, ...]
    values: tuple[Fraction, ...]

    def __post_init__(self):
        values = tuple(self.values)
        if not values or any(type(x) not in (int, Fraction) or x < 0 for x in values):
            raise ValueError("expected nonnegative integer or Fraction weights")
        object.__setattr__(self, "scope", _names(self.scope))
        object.__setattr__(self, "values", tuple(Fraction(x) if type(x) is int else x
                                                 for x in values))

    def at(self, cards, assignment):
        """Evaluate a factor at a state containing its scope."""
        return self.values[_index(cards, self.scope, assignment)]


@dataclass(frozen=True, slots=True)
class Model:
    """Variable names, state counts (indexed from zero), and arbitrary factors."""

    cards: Mapping[str, int]
    factors: tuple[Factor, ...]

    def __post_init__(self):
        cards = dict(self.cards)
        _names(cards)
        if not cards or any(type(n) is not int or n < 1 for n in cards.values()):
            raise ValueError("expected at least one variable and positive state counts")
        factors = tuple(self.factors)
        for f in factors:
            if not isinstance(f, Factor) or not set(f.scope) <= cards.keys():
                raise ValueError("expected a factor on known variables")
            if len(f.values) != _size(cards, f.scope):
                raise ValueError(f"wrong number of entries for {f.scope}")
        object.__setattr__(self, "cards", MappingProxyType(cards))
        object.__setattr__(self, "factors", factors)


def _check_evidence(cards, evidence):
    if not isinstance(evidence, Mapping) or not evidence.keys() <= cards.keys():
        raise ValueError("expected evidence on known variables")
    _index(cards, evidence, evidence)


def _positive(z):
    if z <= 0:
        raise ValueError("zero total weight under evidence")
    return z


def _enumerate(model, evidence, scopes):
    """Independent state-space oracle, including optional raw clique tables."""
    cards = model.cards
    _check_evidence(cards, evidence)
    singles = {v: [0] * n for v, n in cards.items()}
    raw = [{xs: 0 for xs in _states(cards, scope)} for scope in scopes]
    domains = [(evidence[v],) if v in evidence else range(n) for v, n in cards.items()]
    z = Fraction(0)
    for state in product(*domains):
        row = dict(zip(cards, state, strict=True))
        weight = Fraction(1)
        for f in model.factors:
            # Decode directly with trailing-axis strides, independently of Factor.at.
            index, stride = 0, 1
            for v in reversed(f.scope):
                index += row[v] * stride
                stride *= cards[v]
            weight *= f.values[index]
        z += weight
        for v, x in row.items():
            singles[v][x] += weight
        for table, scope in zip(raw, scopes, strict=True):
            table[tuple(row[v] for v in scope)] += weight
    _positive(z)
    marginals = {v: tuple(x / z for x in row) for v, row in singles.items()}
    return z, marginals, tuple(tuple(t.values()) for t in raw)


def brute_force(model, evidence):
    """Return the evidence partition and every singleton posterior, including clamps."""
    z, marginals, _ = _enumerate(model, evidence, ())
    return z, marginals


def _potentials(model, evidence):
    _check_evidence(model.cards, evidence)
    yield from model.factors
    covered = {v for f in model.factors for v in f.scope}
    for v, n in model.cards.items():
        if v in evidence:
            yield Factor((v,), (int(x == evidence[v]) for x in range(n)))
        elif v not in covered:
            yield Factor((v,), (1,) * n)


def _bucket(cards, factors, keep, eliminate=()):
    """Fuse a bucket's product and sum by traversing eliminated axes last."""
    scope = keep + eliminate
    operands = [
        (f.values, [(scope.index(v), cards[v]) for v in f.scope]) for f in factors
    ]
    values = []
    for prefix in _states(cards, keep):
        total = 0
        for suffix in _states(cards, eliminate):
            state = prefix + suffix
            term = Fraction(1)
            for table, axes in operands:
                pos = 0
                for axis, radix in axes:
                    pos = pos * radix + state[axis]
                term *= table[pos]
            total += term
        values.append(total)
    return Factor(keep, values)


def ve(model, query, evidence, order):
    """Eliminate in a full variable permutation, skipping retained query axes.

    Return (evidence partition, normalized Factor) in the requested axis order.
    An empty query computes the partition and a unit scalar factor.
    """
    cards = model.cards
    query, order = _names(query), _names(order)
    if set(order) != cards.keys() or not set(query) <= cards.keys():
        raise ValueError("expected a full permutation and a query on known variables")
    active = list(_potentials(model, evidence))
    for v in order:
        if v in query:
            continue
        bucket = [f for f in active if v in f.scope]
        active = [f for f in active if v not in f.scope]
        keep = tuple(dict.fromkeys(w for f in bucket for w in f.scope if w != v))
        active.append(_bucket(cards, bucket, keep, (v,)))
    raw = _bucket(cards, active, query)
    z = _positive(sum(raw.values))
    return z, Factor(query, (x / z for x in raw.values))


def _triangulate(model):
    """Greedy min-fill elimination with table size and insertion-order tie breaks."""
    cards = model.cards
    neighbors = {v: set() for v in cards}
    for f in model.factors:
        for u, v in combinations(f.scope, 2):
            neighbors[u].add(v)
            neighbors[v].add(u)

    def cost(v):
        missing = sum(y not in neighbors[x] for x, y in combinations(neighbors[v], 2))
        return missing, cards[v] * _size(cards, neighbors[v])

    bags, order = [], []
    while neighbors:
        v = min(neighbors, key=cost)
        order.append(v)
        adjacent = neighbors.pop(v)
        bags.append(adjacent | {v})
        for u in adjacent:
            neighbors[u].remove(v)
            neighbors[u].update(adjacent - {u})
    cliques = tuple(tuple(v for v in cards if v in bag) for bag in bags
                    if not any(bag < other for other in bags))
    return tuple(order), cliques


def _span(cliques):
    """Maximum total separator cardinality. Empty separators join components."""
    sets = list(map(set, cliques))
    inside, outside, edges = {0}, set(range(1, len(sets))), []
    while outside:
        _, i, j = min((-len(sets[i] & sets[j]), i, j) for i in inside for j in outside)
        edges.append((i, j))
        outside.remove(j)
        inside.add(j)
    return tuple(edges)


def _orient(n, edges):
    if len(edges) != n - 1:
        raise ValueError("clique tree must have one fewer edge than nodes")
    adjacent = [[] for _ in range(n)]
    for i, j in edges:
        if any(type(k) is not int or not 0 <= k < n for k in (i, j)) or i == j:
            raise ValueError("invalid clique edge")
        adjacent[i].append(j)
        adjacent[j].append(i)
    parent, walk = {0: None}, [0]
    for i in walk:
        for j in adjacent[i]:
            if j not in parent:
                parent[j] = i
                walk.append(j)
    if len(walk) != n:
        raise ValueError("clique tree is disconnected")
    return adjacent, parent, walk


def _marginalize(cards, scope, factors, target):
    """Sum a product on one clique into a dense subtable."""
    values = [0] * _size(cards, target)
    for row in _states(cards, scope):
        assignment = dict(zip(scope, row, strict=True))
        value = prod(f.at(cards, assignment) for f in factors)
        values[_index(cards, target, assignment)] += value
    return Factor(target, values)


def calibrate(model, evidence, cliques=None, edges=None, *, require_rip=True):
    """Two-pass Shafer-Shenoy calibration with unnormalized messages.

    By default min-fill yields maximal cliques and a maximum-overlap tree.
    With explicit cliques, each factor goes to the first covering clique.
    Disable the running-intersection check only to study invalid decompositions.
    Such results are local beliefs, with singletons read at the first occurrence.
    """
    cards = model.cards
    if cliques is None:
        _, cliques = _triangulate(model)
    cliques = tuple(_names(c) for c in cliques)
    if any(not c for c in cliques) or set().union(*cliques) != cards.keys():
        raise ValueError("nonempty cliques must cover exactly the model variables")
    edges = _span(cliques) if edges is None else tuple(tuple(edge) for edge in edges)
    adjacent, parent, walk = _orient(len(cliques), edges)
    intersections = {}
    for i, j in edges:
        sep = tuple(v for v in cliques[i] if v in cliques[j])
        intersections[i, j] = intersections[j, i] = sep

    # A subgraph induced by k cliques of a tree is connected iff it has k-1 edges.
    rip = all(sum(v in c for c in cliques) == 1 + sum(v in intersections[e] for e in edges)
              for v in cards)
    if require_rip and not rip:
        raise ValueError("running intersection violated")
    local = [[] for _ in cliques]
    for f in _potentials(model, evidence):
        for i, c in enumerate(cliques):
            if set(f.scope).issubset(c):
                local[i].append(f)
                break
        else:
            raise ValueError(f"no clique covers {f.scope}")

    messages = {}

    def send(i, j):
        inputs = local[i] + [messages[k, i] for k in adjacent[i] if k != j]
        target = cliques[i] if j is None else intersections[i, j]
        return _marginalize(cards, cliques[i], inputs, target)

    for i in reversed(walk[1:]):
        messages[i, parent[i]] = send(i, parent[i])
    for j in walk[1:]:
        messages[parent[j], j] = send(parent[j], j)
    beliefs = tuple(send(i, None) for i in range(len(cliques)))
    separators = []
    for i, j in edges:
        scope = intersections[i, j]
        forward, backward = messages[i, j], messages[j, i]
        mu = Factor(scope, (x * y for x, y in zip(forward.values, backward.values, strict=True)))
        for k in (i, j):
            if _marginalize(cards, cliques[k], [beliefs[k]], scope) != mu:
                raise ArithmeticError("calibrated separator mismatch")
        separators.append(mu)

    clique_totals = tuple(sum(f.values) for f in beliefs)
    separator_totals = tuple(sum(f.values) for f in separators)
    z = _positive(clique_totals[0])
    quotient = prod(clique_totals) / prod(separator_totals)
    if quotient != z or any(t != z for t in clique_totals + separator_totals):
        raise ArithmeticError("calibrated partition mismatch")
    marginals = {}
    for c, beta in zip(cliques, beliefs, strict=True):
        for v in c:
            values = _marginalize(cards, c, [beta], (v,)).values
            posterior = tuple(x / z for x in values)
            if marginals.setdefault(v, posterior) != posterior and rip:
                raise ArithmeticError(f"inconsistent marginal for {v}")
    return {
        "rip": rip, "cliques": cliques, "edges": edges, "beliefs": beliefs,
        "separators": tuple(separators), "clique_totals": clique_totals,
        "separator_totals": separator_totals, "z": z, "quotient": quotient,
        "marginals": marginals,
    }


def certify(model, evidence):
    """Cross-check complete calibrated tables and every singleton under each order."""
    forward = tuple(model.cards)
    greedy, cliques = _triangulate(model)
    # The two-position rotation stays distinct after skipping any one of >=4 names.
    orders = tuple(dict.fromkeys((forward, forward[::-1], forward[2:] + forward[:2], greedy)))
    tree = calibrate(model, evidence, cliques)
    tables = tree["beliefs"] + tree["separators"]
    z, marginals, oracle = _enumerate(model, evidence, [t.scope for t in tables])
    if tree["z"] != z or tree["marginals"] != marginals:
        raise ArithmeticError("junction tree disagrees with enumeration")
    if any(t.values != expected for t, expected in zip(tables, oracle, strict=True)):
        raise ArithmeticError("joint clique or separator table differs from enumeration")

    runs = []
    for order in orders:
        mass, _ = ve(model, (), evidence, order)
        residual = abs(mass - z)
        result = {}
        for v in forward:
            total, posterior = ve(model, (v,), evidence, order)
            result[v] = posterior.values
            error = max(abs(x - y) for x, y in zip(result[v], marginals[v], strict=True))
            residual = max(residual, error, abs(total - z))
        if residual:
            raise ArithmeticError(f"elimination disagrees with enumeration for {order}")
        runs.append({"z": mass, "marginals": result, "residual": residual})

    for field in ("beliefs", "separators"):
        tree[field] = tuple({"scope": f.scope, "values": f.values} for f in tree[field])
    tree["jt_marginals"] = tree.pop("marginals")
    return {**tree, "z": z, "marginals": marginals, "orders": orders,
            "ve": tuple(runs), "residual": max(run["residual"] for run in runs)}
