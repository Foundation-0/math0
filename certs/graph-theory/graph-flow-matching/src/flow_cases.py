"""Generate exact directed witnesses by shortest augmenting paths and by hand."""

from collections import deque
from fractions import Fraction
import sys
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from common import encode


def maximum(n, network):
    """Route from 0 to n-1. Each residual arc retains its own original edge."""
    adj = [[] for _ in range(n)]
    for i, (u, v, _) in enumerate(network):
        adj[u].append((v, i, 1))
        adj[v].append((u, i, -1))
    flow = [0] * len(network)
    value = 0
    while True:
        parent = {0: None}
        limit = {0: None}
        todo = deque([0])
        while todo and n - 1 not in parent:
            u = todo.popleft()
            for v, i, direction in adj[u]:
                available = network[i][2] - flow[i] if direction == 1 else flow[i]
                if v not in parent and available > 0:
                    parent[v] = (u, i, direction)
                    limit[v] = available if u == 0 else min(limit[u], available)
                    todo.append(v)
        v = n - 1
        if v not in parent:
            break
        delta = limit[v]
        value += delta
        while v:
            v, i, direction = parent[v]
            flow[i] += direction * delta
    return dict(kind="max_flow", n=n, s=0, t=n - 1, S=sorted(parent),
                T=sorted(set(range(n)) - parent.keys()), value=encode(value),
                edges=[[u, v] for u, v, _ in network],
                capacities=[encode(c) for _, _, c in network], flow=list(map(encode, flow)))


def _bad_diamond(k):
    # Alternating between the two long paths toggles the middle unit arc.
    scale = 2**k
    optimum = maximum(4, [(0, 1, scale), (0, 2, scale), (1, 3, scale),
                          (2, 3, scale), (1, 2, 1)])
    yield optimum
    yield dict(kind="augmentation", optimum=optimum, start=[],
               cycle=[[0, 1, 2, 3], [0, 2, 1, 3]], amounts=[1] * (2 * scale),
               total=2 * scale)


def _proxy(m):
    # Replace r with F(m-1)/F(m). Each subtraction of consecutive Fibonacci
    # numbers leaves the previous one, until the two positive residuals tie.
    fib = [0, 1]
    for _ in range(2, m + 1):
        fib.append(fib[-1] + fib[-2])
    r = Fraction(fib[-2], fib[-1])
    start = [[0, 5, 6, 7]]
    cycle = [[0, 1, 2, 3, 4, 6, 5, 7], [0, 1, 2, 4, 3, 5, 6, 7],
             [0, 2, 1, 3, 4, 5, 6, 7]]
    special = [(1, 2, 1), (3, 4, r), (5, 6, 1)]
    connectors = [(0, 5), (6, 7), (0, 1), (2, 3), (4, 6), (5, 7),
                  (2, 4), (3, 5), (0, 2), (1, 3), (4, 5)]
    optimum = maximum(8, special + [(u, v, 10) for u, v in connectors])
    amounts = [Fraction(f, fib[-1]) for f in fib[:0:-1]]
    yield optimum
    yield dict(kind="augmentation", optimum=optimum, start=start, cycle=cycle,
               amounts=list(map(encode, amounts)), total=encode(sum(amounts)))


def _networks():
    yield maximum(2, [])
    yield maximum(4, [(0, 1, Fraction(3, 5)), (0, 2, Fraction(5, 7)),
                      (1, 2, Fraction(2, 15)), (1, 3, Fraction(1, 2)), (2, 3, 1)])
    yield maximum(4, [(0, 1, 10**16), (0, 2, 1), (1, 3, 10**16), (2, 3, 1)])
    for n in (5, 9, 16, 25):
        yield maximum(n, [(u, v, Fraction((13 * u + 5 * v) % 17, 1 + (u + v) % 6))
                          for u in range(n) for v in range(n) if u != v])
    for width in (2, 5, 9):
        t = 4 * width + 1
        layers = [[0]] + [range(i, i + width) for i in range(1, t, width)] + [[t]]
        yield maximum(t + 1, [(u, v, Fraction(1 + (u + v * v) % 13, 3))
                              for a, b in zip(layers, layers[1:]) for u in a for v in b])
    # A return arc to the source tests net value rather than gross outflow.
    yield dict(kind="max_flow", n=3, s=1, t=2, S=[0, 1], T=[2], edges=[[1, 0], [0, 1], [1, 2]],
               capacities=[3, 1, 4], flow=[1, 1, 4], value=4)
    for k in (4, 10):
        yield from _bad_diamond(k)
    for m in (9, 35, 73):
        yield from _proxy(m)


def _circulations():
    for k in (1, 3, 7, 19):
        # The two directed rings meet across a cut with two oppositely
        # directed arcs. Raising only the inbound floor gives an obstruction.
        graph = [[0, 1], [1, 2], [2, 0], [3, 4], [4, 5], [5, 3], [1, 4], [4, 1]]
        a, b = encode(Fraction(k, 3)), encode(Fraction(k + 1, 3))
        flow = [a] * 3 + [b] * 3 + [a, a]
        upper = [k + 1] * 6 + [a, b]
        lower = [0, 0, a, b, 0, 0, 0, a]
        yield dict(kind="circulation", n=6, edges=graph, lower=lower, upper=upper, flow=flow)
        yield dict(kind="hoffman", n=6, edges=graph, lower=lower[:-1] + [b], upper=upper,
                   S=[0, 1, 2], T=[3, 4, 5], incoming=b, outgoing=a)


def _drift():
    for bits, scale in ((32, 2**24), (64, 10**16)):
        yield dict(kind="drift", bits=bits, fault="gap", n=2, s=0, t=1, S=[0], T=[1],
                   edges=[[0, 1]], capacities=[scale + 1], flow=[scale], value=scale)
        yield dict(kind="drift", bits=bits, fault="conservation", n=4, s=0, t=3,
                   S=[0], T=[1, 2, 3], edges=[[0, 1], [0, 2], [2, 1], [1, 3]],
                   capacities=[scale, 1, 1, scale], flow=[scale, 1, 1, scale], value=scale + 1)


def records():
    yield from _networks()
    yield from _circulations()
    yield from _drift()
