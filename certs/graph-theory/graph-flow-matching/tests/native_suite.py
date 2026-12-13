"""Compare every available kernel to an exact edge-list oracle."""

import random
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from native import Network, build, supported

LIMIT = (1 << 63) - 1


def oracle(n, s, t, arcs, side, unit):
    # Interpret ticks as rational capacities on a 1/unit grid. Traverse
    # adjacency lists built independently of the native matrix layout.
    incoming = [0] * n
    outgoing = [0] * n
    residual = [[] for _ in range(n)]
    forward = [0] * (n * n)
    cut = 0
    for u, v, c, f in arcs:
        if not 0 <= f <= c:
            raise ValueError("invalid bounds")
        if unit != 1:
            c, f = Fraction(c, unit), Fraction(f, unit)
        outgoing[u] += f
        incoming[v] += f
        if u in side and v not in side:
            cut += c
        if f:
            residual[v].append(u)
        if f < c:
            residual[u].append(v)
        forward[u * n + v] = unit * (c - f)
    if max(cut, max(incoming), max(outgoing)) * unit > LIMIT:
        raise OverflowError("sum exceeds int64")
    todo, seen = [s], {s}
    while todo:
        for v in residual[todo.pop()]:
            if v not in seen:
                todo.append(v)
                seen.add(v)
    net = tuple(unit * (a - b) for a, b in zip(outgoing, incoming))
    feasible = net[s] >= 0 and all(x == 0 for v, x in enumerate(net) if v not in {s, t})
    certified = feasible and t not in seen and cut * unit == net[s]
    return net[s], unit * cut, feasible, tuple(forward), net, seen, certified


def random_cases():
    rng = random.Random(84507)
    sizes = (2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65,
             127, 128, 129, 255, 256, 257, 511, 512, 513)
    for n in sizes:
        s, t = rng.sample(range(n), 2)
        side = {s} | {v for v in range(n) if v != t and rng.getrandbits(1)}
        for density in (1, 25, 91):
            arcs = []
            for u in range(n):
                for v in range(n):
                    if u == v or rng.randrange(100) >= density:
                        continue
                    c = rng.randrange(1, 1 << 46)
                    f = 0 if density == 1 else rng.choice((0, c, rng.randrange(c)))
                    arcs.append((u, v, c, f))
            # Give every graph in the smaller sizes a rational interpretation.
            yield n, s, t, arcs, side, 97 if n <= 65 else 1


def boundary_cases():
    # The only augmenting path is 0,2,1,3. Its middle step cancels flow.
    yield 4, 0, 3, [(0, 1, 1, 1), (1, 2, 1, 1), (2, 3, 1, 1),
                    (0, 2, 1, 0), (1, 3, 1, 0)], {0, 1}, 3
    yield 3, 0, 2, [(0, 1, 10**16, 10**16), (1, 2, 10**16, 10**16 - 1)], {0}, 1
    yield 2, 0, 1, [(1, 0, 1, 1)], {0}, 1
    yield 2, 0, 1, [], {0}, 1
    yield 2, 0, 1, [(0, 1, LIMIT, LIMIT)], {0}, 1
    yield 2, 0, 1, [(0, 1, LIMIT, LIMIT), (1, 0, LIMIT, LIMIT)], {0}, 7
    yield 3, 0, 2, [(0, 1, 1, 1), (1, 2, 1, 1), (2, 2, LIMIT - 1, LIMIT - 1)], {0}, 1
    for n in (8, 63, 64, 65, 256, 257, 511, 512, 513):
        route = [(i, i - 1, 17, 15) for i in range(n - 1, 0, -1)]
        yield n, n - 1, 0, route, {n - 1}, 13
        route[n // 2] = (n - 1 - n // 2, n - 2 - n // 2, 15, 15)
        yield n, n - 1, 0, route, set(range(n - 1 - n // 2, n)), 13
    for c, f in ((-1, 0), (0, -1), (LIMIT, -LIMIT - 1), (1, 2), (-LIMIT - 1, 0)):
        for j in (0, 7, 8):
            yield 9, 0, 8, [(1, j, c, f)], {0, 1}, 1
    # Horizontal, vertical and within-lane overflow, including full wraps.
    for columns in ((1, 2), (1, 8), (1, 9, 17), (1, 9, 17, 25)):
        yield 32, 0, 31, [(0, v, LIMIT, 0) for v in columns], {0}, 1
        yield 32, 0, 31, [(0, v, LIMIT, LIMIT) for v in columns], {0, *columns}, 1
        yield 32, 0, 31, [(v, 1, LIMIT, LIMIT) for v in columns], {0}, 1


def rejects(exc, function, *args):
    try:
        function(*args)
    except exc:
        return
    raise RuntimeError(f"expected {exc.__name__}")


def binding_checks():
    failures = [
        (1, 0, 0, [], [0]), (2049, 0, 1, [], [0]), (3, -1, 2, [], [0]),
        (3, 0, 3, [], [0]), (3, 0, 0, [], [0]), (3, 0, 2, [], [0, 0]),
        (3, 0, 2, [], [0, 2]), (3, 0, 2, [], []), (3, 0, 2, [], [0, True]),
        (3, 0, 2, [(0, 1, 0, 0)] * 2, [0]),
    ]
    for arc in ((0, 1, LIMIT + 1, 0), (0, 1, 1, -LIMIT - 2), (1, 3, 0, 0),
                (False, 1, 0, 0), (0, 1, 2.0, 0), (-1, 1, 0, 0)):
        failures.append((3, 0, 2, [arc], [0]))
    for args in failures:
        rejects(ValueError, Network, *args)
    rejects(ValueError, Network(2, 0, 1, [], [0]).evaluate, "unknown")
    return len(failures) + 1


def main():
    build()
    modes = supported() + ("auto",)
    if "scalar" not in modes:
        raise RuntimeError("missing scalar kernel")
    checked = errors = 0
    for cases in (boundary_cases(), random_cases()):
        for n, s, t, arcs, side, unit in cases:
            network = Network(n, s, t, arcs, side)
            try:
                reference = oracle(n, s, t, arcs, side, unit)
            except (ValueError, OverflowError) as exc:
                for mode in modes:
                    rejects(type(exc), network.evaluate, mode)
                errors += 1
            else:
                for mode in modes:
                    r = network.evaluate(mode)
                    actual = r.value, r.cut, r.feasible, r.forward, r.net, r.reachable, r.certified
                    if actual != reference:
                        pairs = enumerate(zip(actual, reference))
                        k = next(i for i, (a, b) in pairs if a != b)
                        raise RuntimeError(f"{mode} case {checked + errors}, n={n}, field {k} differs")
                checked += 1
    print(f"native modes={','.join(modes)} results={checked} errors_matched={errors} "
          f"comparisons={(checked + errors) * len(modes)} binding_checks={binding_checks()} "
          "differing_bits=0")


if __name__ == "__main__":
    main()
