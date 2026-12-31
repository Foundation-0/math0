"""Deterministic typed-row queries and exact, finite schedule frontiers.

Inputs are immutable event and relation sequences. A compilation constructs the
read-only circuit. The allocated work-tape model and its scope are in GRAPH_BOUNDS.md.
"""
import importlib.util
import json
from collections import deque
from functools import lru_cache
from math import comb
from pathlib import Path


def _load_core():
    spec = importlib.util.spec_from_file_location(
        "catalytic_sqrt_space", Path(__file__).with_name("catalytic_sqrt_space.py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


core = _load_core()


def _check(ok, message):
    if not ok:
        raise ValueError(message)


def _validate(n, r, events, start, path):
    _check(n >= 1 and r >= 1 and 0 <= start < n, "bad domain")
    for op, u, a, v in events:
        _check(op in ("put", "drop", "clear", "skip"), "bad event")
        _check(0 <= u < n and 0 <= v < n and 0 <= a < r, "bad event operand")
    _check(all(0 <= a < r for a in path), "bad relation")


def direct(n, r, events, start, path):
    """Materialized last-write table. The integer n denotes a missing row."""
    _validate(n, r, events, start, path)
    rows = {}
    for op, u, a, v in events:
        if op == "put":
            rows[u, a] = v
        elif op == "clear" or (op == "drop" and rows.get((u, a)) == v):
            rows.pop((u, a), None)
    x = start
    for a in path:
        x = rows.get((x, a), n)
        if x == n:
            break
    return x


class _Builder:
    def __init__(self, n):
        self.n = n
        self.nodes = {}

    def gate(self, children, fn):
        i = len(self.nodes)
        self.nodes[i] = (tuple(children), fn)
        return i

    def leaf(self, x):
        return self.gate((), lambda xs: x)

    def select(self, source, rows):
        # Totalize every gate on unused b-bit codes for interpolation.
        k, missing = len(rows), self.n
        return self.gate((source, *rows), lambda xs: xs[1 + xs[0]] if xs[0] < k else missing)

    def finish(self, root):
        """Discard dead versions and number the remaining gates topologically."""
        reachable = {root}
        for j in range(root, -1, -1):
            if j in reachable:
                reachable.update(self.nodes[j][0])
        ids = {j: i for i, j in enumerate(sorted(reachable))}
        nodes, heights = {}, {}
        d = 1
        for j, i in ids.items():
            children, fn = self.nodes[j]
            children = tuple(ids[x] for x in children)
            nodes[i] = children, fn
            heights[i] = 1 + max((heights[x] for x in children), default=-1)
            d = max(d, len(children))
        return nodes, ids[root], self.n.bit_length(), d, heights[ids[root]]


def compile_graph(n, r, events, start, path):
    """Compile a causal version DAG for one endpoint query."""
    _validate(n, r, events, start, path)
    g = _Builder(n)
    missing = g.leaf(n)
    rows = {}
    for op, u, a, v in events:
        if op == "put":
            rows[u, a] = g.leaf(v)
        elif op == "clear":
            rows[u, a] = missing
        elif op == "drop":
            child = rows.get((u, a), missing)
            rows[u, a] = g.gate((child,), lambda xs, v=v: n if xs[0] == v else xs[0])
    x = rows.get((start, path[0]), missing) if path else g.leaf(start)
    for a in path[1:]:
        x = g.select(x, tuple(rows.get((u, a), missing) for u in range(n)))
    return g.finish(x)


def balanced(n, r, events, start, path):
    """Balanced causal DAG. One output gate per possible incoming state."""
    _validate(n, r, events, start, path)
    g = _Builder(n)

    def compose(seq, leaf):
        def visit(lo, hi):
            if hi - lo == 1:
                return leaf(seq[lo])
            mid = (lo + hi) // 2
            left, right = visit(lo, mid), visit(mid, hi)
            return tuple(g.select(x, right) for x in left)

        return visit(0, len(seq))

    @lru_cache(maxsize=None)
    def row(u, a):
        def transfer(event):
            op, s, rel, v = event
            out = list(range(n + 1))
            if (s, rel) == (u, a):
                if op == "put":
                    out = [v] * (n + 1)
                elif op == "clear":
                    out = [n] * (n + 1)
                elif op == "drop":
                    out[v] = n
            return tuple(g.leaf(y) for y in out)

        return compose(events, transfer)[n] if events else g.leaf(n)

    def relation(a):
        return tuple(row(u, a) for u in range(n))

    return g.finish(compose(path, relation)[start] if path else g.leaf(start))


def infer(n, r, events, start, path, tape, audit=None):
    nodes, root, b, d, _ = compile_graph(n, r, events, start, path)
    return core.evaluate(nodes, root, core.Plan(b, d), tape, audit=audit)


def state_count(n, r, t):
    """Number of distinct unversioned tables reachable in t events."""
    _check(n > 0 and r > 0 and t >= 0, "bad dimensions")
    return sum(comb(n * r, j) * n ** j for j in range(min(t, n * r) + 1))


def cliff(h, w, initial=None):
    """One dropped low bit, then h exact inverse shears modulo 2**w."""
    _check(h >= 1 and w >= 2, "bad cliff parameters")
    mask = (1 << w) - 1

    def trial(lossy):
        x = [0] * h + [1] if initial is None else list(initial)
        _check(len(x) == h + 1 and all(0 <= v <= mask for v in x), "invalid shear tape")

        def visit(i):
            if i == h:
                if lossy:
                    x[i] &= ~1
                return
            x[i] = (x[i] + 2 * x[i + 1]) & mask
            visit(i + 1)
            x[i] = (x[i] - 2 * x[i + 1]) & mask

        visit(0)
        return tuple(x)

    return trial(False), trial(True)


def _schedules(nodes, root, b, chunks):
    """All nondominated peak-bit/work pairs in a fixed schedule language.

    A place operation needs one new slot. Delete is free. An optional
    catalytic place can protect any cut of resident values as read-only
    leaves and borrow from the other live slots. See GRAPH_BOUNDS.md.
    """
    _check(b > 0 and root in nodes, "bad width or root")
    index = {v: j for j, v in enumerate(nodes)}
    bit = {v: 1 << j for v, j in index.items()}
    deps = {v: sum(bit[u] for u in set(nodes[v][0])) for v in nodes}
    _check(all((deps[v] < bit[v]) for v in nodes), "need topological order")

    @lru_cache(maxsize=None)
    def macro(v, cut, chunk):
        sub, heights = {}, {}
        pending = [v]
        while pending:
            u = pending.pop()
            if u in sub:
                continue
            if cut & bit[u]:
                sub[u] = ((), lambda xs: 0)  # value immaterial to counts
            else:
                sub[u] = nodes[u]
                pending.extend(nodes[u][0])
        for u in nodes:
            if u in sub:
                heights[u] = 1 + max((heights[x] for x in sub[u][0]), default=-1)
        d = max(1, max(len(xs) for xs, _ in sub.values()))
        p = core.Plan(b, d, chunk=chunk)
        raw = core.space(b, d, heights[v], chunk=chunk)
        pool = d * p.words * (p.size - 1).bit_length()
        return raw, pool, core.calls(sub, v, p)

    labels = {}
    queue = deque()

    def push(s, peak, cost):
        keep = labels.setdefault(s, set())
        if any(a <= peak and c <= cost for a, c in keep):
            return
        keep.difference_update({(a, c) for a, c in keep if a >= peak and c >= cost})
        keep.add((peak, cost))
        queue.append((s, peak, cost))

    push(0, 0, 0)
    done = -1
    while queue:
        s, peak, cost = queue.popleft()
        if s == done or (peak, cost) not in labels[s]:
            continue
        if s & bit[root]:
            push(done, peak, cost)
            continue
        resident = b * s.bit_count()
        for v in nodes:
            if s & bit[v]:
                push(s ^ bit[v], peak, cost)
            elif not (deps[v] & ~s):
                # This always dominates a macro with all children available.
                push(s | bit[v], max(peak, resident + b), cost + 1)
            elif chunks:
                cut = s
                while True:
                    for chunk in chunks:
                        raw, pool, work = macro(v, cut, chunk)
                        shared = min(pool, resident - b * cut.bit_count())
                        push(s | bit[v], max(peak, resident + raw - shared), cost + work)
                    if not cut:
                        break
                    cut = (cut - 1) & s
    return tuple(sorted(labels[done]))


def pebble(nodes, root):
    """Full-output black pebbling frontier in slots, with no sliding."""
    return _schedules(nodes, root, 1, ())


def frontier(nodes, root, b, chunks=(1,)):
    """Hybrid frontier in bits and node entries, compiled schedule model."""
    return _schedules(nodes, root, b, tuple(chunks))


def uniform_frontier(b, d, h, chunks=None):
    """Complete d-ary trees, uniform catalytic bottom, explicit DFS controller.

    Return (bits, node_entries, bottom_height, chunk) for each Pareto point.
    The zero-height bottom denotes pure direct evaluation.
    """
    _check(b >= 1 and d >= 2 and h >= 1, "bad shape")
    chunks = tuple(range(1, b + 1) if chunks is None else chunks)
    _check(all(1 <= c <= b for c in chunks), "bad chunk")
    points = []
    for j in range(h + 1):
        levels = h - j
        siblings = (d - 1) * levels
        leaves = d ** levels
        internal = (leaves - 1) // (d - 1)
        count = internal + leaves
        pc = count.bit_length()   # postorder step or halt
        direct_peak = (siblings + 2) * b if levels else 0
        if not j:
            points.append((pc + direct_peak, count, 0, 0))
            continue
        for c in chunks:
            full, tail = divmod(b, c)
            limbs = full + int(tail != 0)
            samples = 1 + d * (full * ((1 << c) - 1) + (1 << tail) - 1)
            pool = d * limbs * samples.bit_length()
            raw = core.space(b, d, j, chunk=c)
            peak = raw + max(0, siblings * b - pool)
            fan = 2 * d * samples
            work = internal + leaves * ((fan ** (j + 1) - 1) // (fan - 1))
            points.append((pc + max(direct_peak, peak), work, j, c))
    result = []
    for point in sorted(points):
        if not result or point[1] < result[-1][1]:
            result.append(point)
    return tuple(result)


def _ordinary(nodes, root):
    values = {}
    for v, (inputs, fn) in nodes.items():
        values[v] = fn(tuple(values[i] for i in inputs))
    return values[root]


def _ceil_log(size):
    return (max(1, size) - 1).bit_length()


def demo():
    args = (2, 1, (("put", 0, 0, 1), ("put", 1, 0, 0)), 0, (0, 0))
    nodes, root, b, d, h = compile_graph(*args)
    plan = core.Plan(b, d)
    tape = [plan.size - 1] * (d * plan.words)
    saved = tape.copy()
    exact = infer(*args, tape)
    _check(exact == direct(*args) == 0 and tape == saved, "shared query failed")
    scrambled = dict(nodes)
    (prev, row0, row1), gate = scrambled[root]
    scrambled[root] = (prev, row1, row0), gate
    null = core.evaluate(scrambled, root, plan, tape)
    _check(null == 1 and tape == saved, "scramble insensitive or unrestored")

    # Exercise a genuinely branching, balanced event computation catalytically.
    tiny = (1, 1, (("put", 0, 0, 0), ("drop", 0, 0, 0), ("put", 0, 0, 0)), 0, (0, 0))
    dag, top, width, arity, depth = balanced(*tiny)
    p = core.Plan(width, arity)
    pool = [1] * (arity * p.words)
    saved_pool = pool.copy()
    returns = [0] * (depth + 1)

    def audit(node, level, target, before, after):
        lo, hi = target * p.words, (target + 1) * p.words
        _check(before[:lo] == after[:lo] and before[hi:] == after[hi:],
               "interference outside the target")
        returns[level] += 1

    got = core.evaluate(dag, top, p, pool, audit=audit)
    _check(got == direct(*tiny) == 0 and pool == saved_pool, "balanced restore")
    _check(all(returns) and sum(returns) == core.calls(dag, top, p), "missing return")

    seed = 15071

    def draw(limit):
        nonlocal seed
        seed = (1664525 * seed + 1013904223) % (1 << 32)
        return (seed >> 10) % limit

    for _ in range(128):
        n, r = 1 + draw(4), 1 + draw(3)
        events = tuple((("skip", "put", "drop", "clear")[draw(4)], draw(n), draw(r),
                        draw(n)) for _ in range(draw(18)))
        path = tuple(draw(r) for _ in range(draw(9)))
        case = (n, r, events, draw(n), path)
        want = direct(*case)
        for build in (compile_graph, balanced):
            graph, end, _, fan, height = build(*case)
            _check(_ordinary(graph, end) == want, "DAG differential")
            if build is balanced:
                _check(height <= _ceil_log(len(events)) + _ceil_log(len(path))
                       and fan <= n + 2, "composition bound")

    # A tiny fan-in-two shared DAG with a strict recomputation tradeoff.
    edges = ((), (), (), (0, 2), (1, 3), (0, 4))
    witness = {i: (children, lambda xs: sum(xs) % 2) for i, children in enumerate(edges)}
    classic = pebble(witness, 5)
    mixed = frontier(witness, 5, 1)
    _check(classic == ((3, 7), (4, 6)) and mixed == classic, "pebbling frontier")
    for w in range(2, 12):
        for height in range(1, 2 * w + 2):
            clean, dirty = cliff(height, w)
            _check(clean == (0,) * height + (1,), "clean corruption")
            _check(clean != dirty and cliff(height, w, dirty) == (dirty, dirty),
                   "failed collision witness")
            _check(all((x - y + (-2) ** (height - i)) % (1 << w) == 0
                       for i, (x, y) in enumerate(zip(dirty, clean))), "cliff law")
    envelope = uniform_frontier(32, 2, 16)
    _check(len(envelope) == 14 and envelope[-1] == (593, 131071, 0, 0)
           and envelope[0] == (395, 7 + 8 * sum(8164 ** i for i in range(14)), 13, 8),
           "missing storage crossover")
    return {"uniform_points": len(envelope), "uniform_min_bits": envelope[0],
            "uniform_min_work": envelope[-1], "endpoint": exact, "scrambled": null, "direct_cases": 128,
            "shared_shape": [b, d, h], "balanced_shape": [width, arity, depth],
            "shared_calls": core.calls(nodes, root, plan),
            "balanced_calls": sum(returns), "returns_by_depth": returns,
            "frontier": mixed, "permanent_slots": len(witness),
            "online_bits_2_1_2": _ceil_log(state_count(2, 1, 2)),
            "cliff_6_8": cliff(6, 8), "cliff_checks": 140}


if __name__ == "__main__":
    print(json.dumps(demo(), sort_keys=True, separators=(",", ":")))
