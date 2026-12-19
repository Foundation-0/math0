"""Construct integer certificates without using Riemann–Roch to infer ranks."""

from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import lcm


def apply(graph, divisor, script):
    """The i-th coordinate of Lf is the net outflow from i."""
    return [divisor[i] - sum(m * (script[i] - script[j]) for j, m in row)
            for i, row in enumerate(graph.adj)]


def burn(graph, divisor, q):
    """Propagate simultaneous waves by counting edges as their sources burn."""
    waves = [-1] * graph.n
    waves[q] = 0
    remaining = divisor.copy()
    queue = [q]
    for u in queue:
        for v, weight in graph.adj[u]:
            if waves[v] == -1:
                remaining[v] -= weight
                if remaining[v] < 0:
                    waves[v] = waves[u] + 1
                    queue.append(v)
    return waves


def grounded_inverse(graph, away):
    """Gauss–Jordan over the rationals, then a common integer denominator."""
    rows = [[Fraction(graph.L[u][v]) for v in away]
            + [Fraction(u == v) for v in away] for u in away]
    for i, row in enumerate(rows):
        # Successive pivots are positive by positive definiteness.
        pivot = row[i]
        rows[i] = [x / pivot for x in row]
        for j, other in enumerate(rows):
            if i != j and other[i]:
                rows[j] = [x - other[i] * y for x, y in zip(other, rows[i])]
    inverse = [row[len(away):] for row in rows]
    denominator = lcm(*(x.denominator for row in inverse for x in row))
    return [[int(denominator * x) for x in row] for row in inverse], denominator


class Reducer:
    def __init__(self, graph, q):
        if type(q) is not int or q not in graph.vertices:
            raise ValueError("invalid root")
        self.graph, self.q = graph, q
        self.away = [v for v in graph.vertices if v != q]
        self.inverse, self.scale = grounded_inverse(graph, self.away)
        self.offset = self.solve([d - 1 for d in graph.degree])

    def solve(self, d):
        return [sum(x * d[j] for j, x in zip(self.away, row)) for row in self.inverse]

    def reduce(self, d):
        """Return the normalised script, reduced divisor and burn times."""
        graph = self.graph
        if len(d) != graph.n or any(type(x) is not int for x in d):
            raise ValueError("expected an integer divisor")
        f = [0] * graph.n
        if any(not 0 <= d[i] < graph.degree[i] for i in self.away):
            numerators = self.solve(d)
            if any(x % self.scale for x in numerators):
                numerators = [x - y for x, y in zip(numerators, self.offset)]
            for i, x in zip(self.away, numerators):
                f[i] = x // self.scale
        reduced = apply(graph, d, f)
        while True:
            waves = burn(graph, reduced, self.q)
            if -1 not in waves:
                return f, reduced, waves
            # The unburnt set may fire in full. Repeat that same legal
            # move up to the first exhausted boundary vertex.
            stuck = [int(t < 0) for t in waves]
            delta = apply(graph, [0] * graph.n, stuck)
            count = min(x // -y for x, y in zip(reduced, delta) if y < 0)
            if count < 1:
                raise ArithmeticError("illegal set firing")
            f = [a + count*b for a, b in zip(f, stuck)]
            reduced = [a + count*b for a, b in zip(reduced, delta)]

    def rank(self, d):
        """Find the first failing degree. Only the last winning layer is needed."""
        initial, result, burn_times = self.reduce(d)
        reduction = dict(script=initial, reduced=result, waves=burn_times)
        lower = []
        for degree in range(max(0, sum(d) + 1) + 1):
            successes = []
            for chips in combinations_with_replacement(self.graph.vertices, degree):
                residual = d.copy()
                for v in chips:
                    residual[v] -= 1
                f, reduced, waves = self.reduce(residual)
                if reduced[self.q] < 0:
                    blocker = dict(chips=list(chips), script=f, reduced=reduced, waves=waves)
                    return dict(divisor=d, rank=degree-1, reduction=reduction,
                                wins=lower, blocker=blocker)
                successes.append([list(chips), f])
            lower = successes
        raise ArithmeticError("negative degree cannot win")


def classes(graph):
    """List all reduced off-root vectors, with the root set for degree g."""
    for tail in product(*(range(d) for d in graph.degree[1:])):
        d = [graph.g - sum(tail), *tail]
        waves = burn(graph, d, 0)
        if -1 not in waves:
            yield dict(graph=graph.name, divisor=d, waves=waves)


def orientation(graph, order):
    """An earlier endpoint contributes one chip to the later endpoint."""
    position = {v: i for i, v in enumerate(order)}
    d = [-1] * graph.n
    for u, v in graph.edges:
        d[max((u, v), key=position.get)] += 1
    return d


def examples(graph):
    """Labelled divisors are fixed before any rank computation."""
    zero = [0] * graph.n
    seeds = [zero, graph.K, orientation(graph, list(graph.vertices))]
    for degree in range(-1, graph.g + 3):
        seeds.append([degree] + zero[1:])
        spread = zero.copy()
        for i in range(abs(degree)):
            spread[(3*i + 1) % graph.n] += 1 if degree > 0 else -1
        seeds.append(spread)
    for i in range(4):
        d = [(v*v + (i+1)*v + i) % 5 - 2 for v in graph.vertices]
        d[i % graph.n] += max(0, graph.g - 1) + i - sum(d)
        seeds.append(d)
    seen = set()
    for d in seeds:
        if tuple(d) not in seen:
            seen.add(tuple(d))
            yield d


def pairs(graph):
    reducers = [Reducer(graph, q) for q in graph.vertices]
    for i, d in enumerate(examples(graph)):
        dual = [k-x for k, x in zip(graph.K, d)]
        reducer = reducers[i % graph.n]
        yield dict(graph=graph.name, q=reducer.q, left=reducer.rank(d), right=reducer.rank(dual))


def obstructions(graph):
    """Give an orientation and an explicit reduction for every choice of source."""
    for q in graph.vertices:
        order = [q] + [v for v in graph.vertices if v != q]
        d = orientation(graph, order)
        f, reduced, waves = Reducer(graph, q).reduce(d)
        yield dict(graph=graph.name, order=order, divisor=d, script=f, reduced=reduced, waves=waves)


def greedy(graph):
    d = [-1, 1]
    states = [d]
    for _ in graph.vertices:
        debtor = min(graph.vertices, key=d.__getitem__)
        f = [0] * graph.n
        f[debtor] = -1
        d = apply(graph, d, f)
        states.append(d)
    return dict(graph=graph.name, states=states, q=0, waves=burn(graph, states[0], 0))


def native_stream(graphs, states, obstacles):
    """Use signed translates of the threshold cases, plus incomplete burns."""
    rows = []

    def append(graph, q, d, f, result, waves):
        fields = [graph.n, len(graph.edges), q]
        fields.extend(v for edge in graph.edges for v in edge)
        fields.extend(d + f + result + waves)
        rows.append(" ".join(map(str, fields)))

    for index, state in enumerate(states):
        graph = graphs[state["graph"]]
        for extra in (-1, 0):
            result = state["divisor"].copy()
            result[0] += extra
            f = [(19*i + 31*index + extra) % 41 - 20 for i in graph.vertices]
            d = apply(graph, result, [-x for x in f])
            append(graph, 0, d, f, result, state["waves"])
    for case in obstacles:
        graph, q = graphs[case["graph"]], case["order"][0]
        append(graph, q, case["divisor"], case["script"], case["reduced"], case["waves"])
        if graph.n > 1:
            for d in (graph.degree, [x if i != (q+1) % graph.n else 0
                                     for i, x in enumerate(graph.degree)]):
                append(graph, q, d, [0]*graph.n, d, burn(graph, d, q))
    return ("\n".join([str(len(rows)), *rows]) + "\n").encode("ascii")
