"""Exact parallel sum-product and max-product on a bipartite tree."""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import prod
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from inference import Model

Node = str | int  # variable name or factor index


@dataclass(frozen=True)
class Message:
    sums: tuple[Fraction, ...]
    maxima: tuple[Fraction, ...]
    # One joint maximizing factor row per target state. Joint choices matter on ties.
    rows: tuple[tuple[int, ...], ...] = ()


def _farthest(graph, start):
    distance = {start: 0}
    fringe = deque([start])
    while fringe:
        node = fringe.popleft()
        for child in graph[node]:
            if child not in distance:
                fringe.append(child)
                distance[child] = distance[node] + 1
    if len(distance) != len(graph):
        raise ValueError("disconnected factor graph")
    return node, distance[node]


def _network(model: Model):
    graph: dict[Node, list[Node]] = {x: [] for x in model.cards}
    if not graph:
        raise ValueError("a tree needs at least one variable")
    constant = Fraction(1)
    for index, factor in enumerate(model.factors):
        if not factor.scope:
            constant *= factor.values[0]
            continue
        graph[index] = list(factor.scope)
        for x in factor.scope:
            graph[x].append(index)
    if sum(map(len, graph.values())) != 2 * (len(graph) - 1):
        raise ValueError("wrong edge count for a tree")
    endpoint, _ = _farthest(graph, next(iter(graph)))
    _, diameter = _farthest(graph, endpoint)
    return graph, constant, diameter


def _variable(card: int, incoming: list[Message], scale=Fraction(1)) -> Message:
    return Message(
        tuple(prod((m.sums[i] for m in incoming), start=scale) for i in range(card)),
        tuple(prod((m.maxima[i] for m in incoming), start=scale) for i in range(card)),
    )


def _factor(model: Model, index, target, messages) -> Message:
    factor = model.factors[index]
    column = factor.scope.index(target)
    card = model.cards[target]
    sums = [Fraction(0)] * card
    maxima = [Fraction(-1)] * card
    rows = [()] * card
    incoming = [(j, messages[x, index]) for j, x in enumerate(factor.scope) if x != target]
    ranges = (range(model.cards[x]) for x in factor.scope)
    for row, weight in zip(product(*ranges), factor.values, strict=True):
        total = best = weight
        for j, msg in incoming:
            total *= msg.sums[row[j]]
            best *= msg.maxima[row[j]]
        k = row[column]
        sums[k] += total
        if best > maxima[k]:
            maxima[k] = best
            rows[k] = row
    return Message(tuple(sums), tuple(maxima), tuple(rows))


def _propagate(model: Model, graph, diameter):
    # A message is final once the entire component behind its sender has arrived.
    # Freeze each batch until the end of the round to enforce parallel semantics.
    messages: dict[tuple[Node, Node], Message] = {}
    pending = [(u, v) for u in graph for v in graph[u]]
    counts = []
    while pending:
        batch = {}
        waiting = []
        for u, v in pending:
            sources = [w for w in graph[u] if w != v]
            if any((w, u) not in messages for w in sources):
                waiting.append((u, v))
            elif isinstance(u, str):
                batch[u, v] = _variable(model.cards[u], [messages[w, u] for w in sources])
            else:
                batch[u, v] = _factor(model, u, v, messages)
        if not batch:
            raise ArithmeticError("tree schedule stalled")
        messages.update(batch)
        counts.append(len(batch))
        pending = waiting
    if len(counts) != diameter or len(messages) != 2 * (len(graph) - 1):
        raise ArithmeticError("incomplete diameter schedule")
    return messages, counts


def _traceback(model: Model, graph, messages, beliefs):
    root = next(iter(model.cards))
    scores = beliefs[root].maxima
    assignment = {root: scores.index(max(scores))}
    stack = [(root, None)]
    while stack:
        x, parent = stack.pop()
        for index in graph[x]:
            if index == parent:
                continue
            row = messages[index, x].rows[assignment[x]]
            for y, value in zip(model.factors[index].scope, row, strict=True):
                if y != x:
                    assignment[y] = value
                    stack.append((y, index))
    return assignment


def _weight(model: Model, assignment) -> Fraction:
    return prod((f.at(model.cards, assignment) for f in model.factors), start=Fraction(1))


def _enumerate(model: Model):
    for row in product(*(range(c) for c in model.cards.values())):
        assignment = dict(zip(model.cards, row, strict=True))
        yield assignment, _weight(model, assignment)


def _compare(model: Model, beliefs, assignment):
    totals = {x: [Fraction(0)] * c for x, c in model.cards.items()}
    maxima = {x: [Fraction(0)] * c for x, c in model.cards.items()}
    partition = maximum = Fraction(0)
    count = 0
    for state, weight in _enumerate(model):
        count += 1
        partition += weight
        maximum = max(maximum, weight)
        for x, i in state.items():
            totals[x][i] += weight
            maxima[x][i] = max(maxima[x][i], weight)
    if partition <= 0:
        raise ValueError("the distribution has zero mass")
    for x, belief in beliefs.items():
        if belief.sums != tuple(totals[x]) or belief.maxima != tuple(maxima[x]):
            raise ArithmeticError(f"exhaustive marginal comparison failed at {x}")
    if set(assignment) != set(model.cards) or _weight(model, assignment) != maximum:
        raise ArithmeticError("traceback failed exhaustive MAP comparison")
    return count, partition, maximum


def certify(model: Model) -> dict:
    """Verify all unnormalized sum and max marginals plus one global MAP.

    Rounds count completion of both directions of every edge. Some numerical
    beliefs can stabilize before the last dependency arrives.
    """
    graph, constant, diameter = _network(model)
    messages, counts = _propagate(model, graph, diameter)
    beliefs = {
        x: _variable(card, [messages[i, x] for i in graph[x]], constant)
        for x, card in model.cards.items()
    }
    assignment = _traceback(model, graph, messages, beliefs)
    states, partition, maximum = _compare(model, beliefs, assignment)
    return {
        "diameter": diameter,
        "rounds": len(counts),
        "messages_per_round": counts,
        "states": states,
        "partition": partition,
        "marginals": {x: [v / partition for v in b.sums] for x, b in beliefs.items()},
        "max_marginals": {x: list(b.maxima) for x, b in beliefs.items()},
        "map": assignment,
        "map_weight": maximum,
    }


class NonMaximizer(ValueError):
    """An in-domain assignment has a strictly better competitor."""


def verify_map(model: Model, assignment: dict[str, int]) -> Fraction:
    """Accept every maximizer, including ties, after a complete state scan."""
    if set(assignment) != set(model.cards) or any(
        type(assignment[x]) is not int or not 0 <= assignment[x] < card
        for x, card in model.cards.items()
    ):
        raise ValueError("invalid assignment")
    score = _weight(model, assignment)
    best = max(weight for _, weight in _enumerate(model))
    if best <= 0:
        raise ValueError("the distribution has zero mass")
    if score != best:
        raise NonMaximizer(f"weight {score} falls short of {best}")
    return score


def obstruction(model: Model) -> dict:
    """Exhibit an in-domain assignment that fails exhaustive MAP verification."""
    result = certify(model)
    forged, weight = min(_enumerate(model), key=lambda item: item[1])
    if weight >= result["map_weight"]:
        raise ValueError("uniform distribution has no suboptimal state")
    try:
        verify_map(model, forged)
    except NonMaximizer:
        return {
            "states": result["states"],
            "forged": forged,
            "forged_weight": weight,
            "map": result["map"],
            "map_weight": result["map_weight"],
            "gap": result["map_weight"] - weight,
        }
    raise ArithmeticError("suboptimal assignment was accepted")
