"""Exact rank oracles on labeled elements. Bit i always denotes element i."""

from collections import Counter
from fractions import Fraction
from math import isqrt


class CertificateError(ValueError):
    """A witness or a mathematical precondition failed."""


def require(condition, message):
    if not condition:
        raise CertificateError(message)


def bits(mask):
    """Iterate through the singleton masks in a nonnegative integer."""
    require(type(mask) is int and mask >= 0, "invalid mask")
    while mask:
        yield mask & -mask
        mask &= mask - 1


def indices(mask):
    return (b.bit_length() - 1 for b in bits(mask))


def linear_rank(columns, p, mask):
    """Rank of selected columns over Q (p=0) or a prime field.

    A sparse echelon basis is indexed by leading row. Entries in a
    positive-characteristic input must be integers.
    """
    require(type(p) is int and (p == 0 or (p >= 2 and
            all(p % q for q in range(2, isqrt(p) + 1)))), "expected zero or a prime")
    require(type(mask) is int and 0 <= mask < 1 << len(columns), "invalid column mask")
    height = len(columns[0]) if columns else 0
    pivots = {}
    for j in indices(mask):
        col = columns[j]
        require(len(col) == height, "ragged matrix")
        require(all(type(a) is int or (not p and type(a) is Fraction) for a in col),
                "inexact matrix entry")
        v = [a % p if p else Fraction(a) for a in col]
        for i in range(height):
            if not v[i]:
                continue
            if i not in pivots:
                inverse = pow(v[i], -1, p) if p else 1 / v[i]
                pivots[i] = [(a * inverse) % p if p else a * inverse for a in v]
                break
            v = [(a - v[i] * b) % p if p else a - v[i] * b
                 for a, b in zip(v, pivots[i])]
    return len(pivots)


def graphic_rank(vertices, edges, mask):
    """Sum |component| - 1 using traversal, with isolated vertices included."""
    require(type(vertices) is int and vertices >= 0, "invalid vertex count")
    require(type(mask) is int and 0 <= mask < 1 << len(edges), "invalid edge mask")
    neighbors = [set() for _ in range(vertices)]
    for i in indices(mask):
        a, b = edges[i]
        require(0 <= a < vertices and 0 <= b < vertices, "invalid endpoint")
        neighbors[a].add(b)
        neighbors[b].add(a)
    unseen = set(range(vertices))
    rank = vertices
    while unseen:
        rank -= 1
        stack = [unseen.pop()]
        while stack:
            new = neighbors[stack.pop()] & unseen
            unseen.difference_update(new)
            stack.extend(new)
    return rank


def transversal_rank(slots, mask):
    """slots[i] is the set of right vertices available to left vertex i."""
    require(type(mask) is int and 0 <= mask < 1 << len(slots), "invalid left mask")
    reachable = {0}
    for i in indices(mask):
        reachable |= {used | b for used in reachable for b in bits(slots[i] & ~used)}
    return max(map(int.bit_count, reachable))


def partition_rank(colors, mask):
    """Capacity one in each color class."""
    require(type(mask) is int and 0 <= mask < 1 << len(colors), "invalid color mask")
    return len({colors[i] for i in indices(mask)})


def dual_table(ranks):
    full = len(ranks) - 1
    return tuple(a.bit_count() + ranks[full ^ a] - ranks[full] for a in range(full + 1))


def rank_closure(n, independent):
    """Recover the maximum independent subset size of each restriction."""
    require(type(n) is int and 0 <= n <= 16, "ground set outside table limit")
    sizes = [-1] * (1 << n)
    for a in independent:
        require(type(a) is int and 0 <= a < len(sizes), "set outside ground set")
        sizes[a] = a.bit_count()
    require(sizes[0] == 0, "empty set missing")
    for a in range(1, len(sizes)):
        if sizes[a] < 0:
            sizes[a] = max(sizes[a ^ b] for b in bits(a))
    return tuple(sizes)


def exchange_failure(independent):
    """First pair (small, large) with no augmenting element, or None."""
    for a in sorted(independent):
        for b in sorted(independent):
            if a.bit_count() < b.bit_count() and not any(
                    a | e in independent for e in bits(b & ~a)):
                return a, b
    return None


def greedy(independent, weights):
    """Descending weight, breaking ties by smaller element index."""
    require(all(type(w) in (int, Fraction) for w in weights), "inexact weight")
    chosen = 0
    for i in sorted(range(len(weights)), key=weights.__getitem__, reverse=True):
        candidate = chosen | (1 << i)
        if candidate in independent:
            chosen = candidate
    return chosen


def weight(mask, weights):
    return sum((weights[i] for i in indices(mask)), Fraction(0))


def certify_greedy(ranks, weights):
    """Compare a greedy basis with every basis, including ties and negative weights."""
    require(len(ranks) == 1 << len(weights), "wrong weight count")
    independent = {s for s, r in enumerate(ranks) if r == s.bit_count()}
    chosen = greedy(independent, weights)
    require(chosen in independent and chosen.bit_count() == ranks[-1], "incomplete basis")
    scores = Counter(weight(s, weights) for s in independent if s.bit_count() == ranks[-1])
    best = max(scores)
    require(weight(chosen, weights) == best, "suboptimal basis")
    return {"weights": [str(w) for w in weights], "basis": chosen, "value": str(best),
            "optimal_bases": scores[best], "bases_checked": sum(scores.values())}


def _prefix_counts(n, ranks, independent):
    """Count orderings by (processed prefix set, selected set).

    Appending one element acts identically on all orders in a state.
    The counters thus certify coverage without enumerating n! paths.
    """
    from math import factorial

    layer = Counter({(0, 0): 1})
    states = 1
    for _ in range(n):
        next_layer = Counter()
        for (prefix, chosen), count in layer.items():
            for e in bits(((1 << n) - 1) ^ prefix):
                new = chosen | e if chosen | e in independent else chosen
                require(new.bit_count() == ranks[prefix | e], "greedy prefix lost rank")
                next_layer[prefix | e, new] += count
        layer = next_layer
        states += len(layer)
    orders = sum(layer.values())
    require(orders == factorial(n), "ordering coverage")
    return states, orders


def certify_axioms(n, ranks):
    """Check a complete rank table and its induced independent family."""
    require(type(n) is int and 0 <= n <= 12 and len(ranks) == 1 << n,
            "invalid rank table dimensions")
    require(all(type(r) is int and 0 <= r <= a.bit_count() for a, r in enumerate(ranks)),
            "rank out of bounds")
    independent = {a for a, r in enumerate(ranks) if a.bit_count() == r}
    require(rank_closure(n, independent) == tuple(ranks), "incorrect restriction rank")
    hereditary = 0
    for a in independent:
        sub = a
        while True:
            require(sub in independent, "heredity")
            hereditary += 1
            if sub == 0:
                break
            sub = (sub - 1) & a
    augmentation = 0
    for a in independent:
        for b in independent:
            if a.bit_count() < b.bit_count():
                require(any(a | e in independent for e in bits(b & ~a)), "augmentation")
                augmentation += 1
    for a, ra in enumerate(ranks):
        for b, rb in enumerate(ranks):
            if ra + rb < ranks[a | b] + ranks[a & b]:
                raise CertificateError(f"submodularity at {a}, {b}")

    circuits = [a for a in range(1 << n) if a not in independent and
                all(a ^ e in independent for e in bits(a))]
    eliminations = 0
    for i, a in enumerate(circuits):
        for b in circuits[:i]:
            for e in bits(a & b):
                allowed = (a | b) ^ e
                require(any(c & allowed == c for c in circuits), "circuit elimination")
                eliminations += 1
    states, orders = _prefix_counts(n, ranks, independent)
    return {"n": n, "rank": ranks[-1], "ranks": list(ranks),
            "independent": len(independent),
            "bases": sum(a.bit_count() == ranks[-1] for a in independent),
            "circuits": circuits, "hereditary_pairs": hereditary,
            "augmentation_pairs": augmentation, "submodular_pairs": len(ranks) ** 2,
            "eliminations": eliminations, "prefix_states": states, "orders": orders}


def intersection(tables):
    """All primal subsets and all labeled rank partitions, including empty parts."""
    from itertools import product

    require(len(tables) in (2, 3), "expected two or three matroids")
    full = len(tables[0]) - 1
    n = full.bit_length()
    require(full == (1 << n) - 1 and all(len(t) == full + 1 for t in tables),
            "ground set mismatch")
    feasible = [a for a in range(full + 1) if all(t[a] == a.bit_count() for t in tables)]
    witness = max(feasible, key=int.bit_count)
    primal = witness.bit_count()
    dual = n + 1
    best = None
    count = 0
    for labels in product(range(len(tables)), repeat=n):
        parts = [0] * len(tables)
        for i, group in enumerate(labels):
            parts[group] |= 1 << i
        values = [t[a] for t, a in zip(tables, parts)]
        bound = sum(values)
        require(primal <= bound, "rank bound violated")
        if bound < dual:
            dual = bound
            best = parts
            count = 0
        if bound == dual:
            count += 1
            # Prefer a witness using more positive terms.
            if sum(bool(x) for x in values) > sum(t[a] > 0 for t, a in zip(tables, best)):
                best = parts
    if len(tables) == 2:
        require(primal == dual, "intersection gap")
    return {"set": witness, "primal": primal, "parts": best,
            "terms": [t[a] for t, a in zip(tables, best)], "dual": dual,
            "gap": dual - primal, "subsets": full + 1, "feasible": len(feasible),
            "partitions": len(tables) ** n, "minimizers": count}


def greedy_failure():
    """Maximal independent sets {0} and {1,2}."""
    family = {0, 1, 2, 4, 6}
    weights = (3, 2, 2)
    ranks = rank_closure(3, family)
    require(all(a ^ e in family for a in family for e in bits(a)), "not hereditary")
    pair = exchange_failure(family)
    chosen = greedy(family, weights)
    best = max(family, key=lambda a: weight(a, weights))
    require(pair is not None and weight(chosen, weights) < weight(best, weights),
            "missing exchange obstruction")
    a, b = 3, 5
    require(ranks[a] + ranks[b] < ranks[a | b] + ranks[a & b], "missing rank failure")
    return {"kind": "obstruction", "name": "greedy-failure", "family": sorted(family),
            "weights": list(weights), "exchange": list(pair), "ranks": list(ranks),
            "submodular_failure": [a, b], "greedy": chosen, "best": best,
            "greedy_value": int(weight(chosen, weights)), "best_value": int(weight(best, weights))}
