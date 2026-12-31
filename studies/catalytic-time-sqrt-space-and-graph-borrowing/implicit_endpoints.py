"""Rereadable typed endpoints with an implicit, fan-in-three circuit.

Call implicit(n, r, events, start, path) on immutable tuples with the same
event semantics as catalytic_graph_inference.direct. The returned tuple
(nodes, root, b, d, h) is ready for catalytic_sqrt_space.evaluate with
Plan(b, d). The implementation stores references to the inputs. It neither
builds a node table nor memoizes answers. It validates the inputs once.

Split each nontrivial interval into left and right halves. Its value on x
is right(left(x)). A full binary selector reads the b bits of left(x)
from high to low. A gate has children (left, zero_branch, one_branch).
At the bottom, the branch prefix becomes the right interval's literal
input. Repeated left subcircuits share the same name and are recomputed
by the evaluator. Every gate is total on all b-bit input codes.

A walk of length one expands directly into the event interval for one
key with incoming row n. Event transfers can replace n with a vertex.
A walk started at n stays there. Codes above n give n on both sides.
Empty intervals give the identity on valid inputs. Concatenation then
proves the endpoint by induction. One interval split adds at most b
edges to the greater subheight. Thus d <= 3 and a safe height h is
b * (ceil_log2(max(1,T)) + ceil_log2(max(1,len(path)))) for T events.

A node name contains its row key (u,a), interval [lo,hi), incoming x,
next bit and accumulated prefix. The sentinel u=n selects a walk.
Following a path updates one such name using only the input and current
child index. A fixed combinational path decoder can recover it from the
evaluation stack. A sequential decoder also needs interval, key, word
and path counters. Host tuples and test oracles are outside the registered
state count. Bounded fan-in trades extra height and replay for shorter
input tuples. No large-instance runtime benefit is assumed.
"""


def _check(ok, message):
    if not ok:
        raise ValueError(message)


def _constant(value):
    return (), lambda xs: value


def _log(length):
    return (max(1, length) - 1).bit_length()


class _Oracle:
    __slots__ = ("n", "events", "path", "top")

    def __init__(self, n, events, path):
        self.n = n
        self.events = events
        self.path = path
        self.top = n.bit_length() - 1

    def __getitem__(self, name):
        u, a, lo, hi, x, bit, prefix = name
        n = self.n
        if x > n or (u == n and x == n):
            return _constant(n)
        if u == n and hi - lo == 1:
            u, a, lo, hi, x = x, self.path[lo], 0, len(self.events), n
        if hi == lo:
            return _constant(x)
        if hi - lo == 1:
            op, source, relation, value = self.events[lo]
            if (u, a) == (source, relation):
                if op == "put":
                    x = value
                elif op == "clear" or (op == "drop" and x == value):
                    x = n
            return _constant(x)

        mid = (lo + hi) // 2
        left = (u, a, lo, mid, x, self.top, 0)

        def branch(choice):
            chosen = prefix | (choice << bit)
            if bit == 0:
                return (u, a, mid, hi, chosen, self.top, 0)
            return (u, a, lo, hi, x, bit - 1, chosen)

        children = (left, branch(0), branch(1))
        return children, lambda xs: xs[1 + ((xs[0] >> bit) & 1)]


def implicit(n, r, events, start, path):
    """Return a random-access gate oracle, root name, width, arity and height bound."""
    _check(type(n) is int and type(r) is int and n > 0 and r > 0, "bad domain")
    _check(type(start) is int and 0 <= start < n, "bad start")
    _check(type(events) is tuple and type(path) is tuple, "need immutable inputs")
    for event in events:
        _check(type(event) is tuple and len(event) == 4, "bad event")
        op, u, a, v = event
        _check(op in ("put", "clear", "drop", "skip"), "bad operation")
        _check(all(type(i) is int for i in (u, a, v)) and
               0 <= u < n and 0 <= a < r and 0 <= v < n, "bad operand")
    _check(all(type(a) is int and 0 <= a < r for a in path), "bad path")
    b = n.bit_length()
    root = (n, 0, 0, len(path), start, b - 1, 0)
    h = b * (_log(len(events)) + _log(len(path))) if path else 0
    return _Oracle(n, events, path), root, b, 3 if h else 1, h


def demo():
    import sys
    from pathlib import Path

    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import catalytic_graph_inference as graph
    import catalytic_sqrt_space as core

    def inspect(nodes, name):
        inputs, gate = nodes[name]
        children = tuple(inspect(nodes, child) for child in inputs)
        result = gate(tuple(v for v, _ in children))
        return result, 1 + max((h for _, h in children), default=-1)

    events = (("put", 0, 0, 1), ("put", 1, 1, 0), ("drop", 0, 0, 0),
              ("drop", 0, 0, 1), ("put", 0, 0, 0), ("clear", 1, 1, 0),
              ("skip", 1, 0, 1), ("put", 1, 1, 1))
    cases = 0
    for length in range(len(events) + 1):
        for start in range(2):
            for path in ((), (0,), (1,), (0, 1), (1, 0), (0, 1, 0), (1, 1, 0, 1)):
                args = (2, 2, events[:length], start, path)
                nodes, root, b, d, h = implicit(*args)
                result, depth = inspect(nodes, root)
                _check(result == graph.direct(*args), "endpoint mismatch")
                _check(depth <= h and d <= 3 and b == 2, "shape mismatch")
                cases += 1

    # Code 3 is padding. Code 2 is missing and a put can revive it.
    nodes, root, _, _, _ = implicit(2, 2, events[:1], 0, (0, 0))
    for u, x, want in ((0, 3, 2), (2, 3, 2), (0, 2, 1), (2, 2, 2)):
        _check(inspect(nodes, (u, 0, 0, 1, x, 1, 0)) == (want, 0), "padding")
    selector = nodes[root][1]
    for value in range(4):
        _check(selector((value, 0, 1)) == value >> 1, "selector bit")

    small = (1, 1, (("put", 0, 0, 0), ("drop", 0, 0, 0),
                    ("put", 0, 0, 0)), 0, (0, 0))
    nodes, root, b, d, h = implicit(*small)
    p = core.Plan(b, d)
    tape = [7, 5, 3]
    before = tuple(tape)
    counts = [0] * (h + 1)

    def audit(node, level, target, old, new):
        counts[level] += 1
        _check(old[:target] + old[target+1:] == new[:target] + new[target+1:],
               "non-target register changed")

    result = core.evaluate(nodes, root, p, tape, audit)
    _check(result == graph.direct(*small) == 0 and tuple(tape) == before,
           "catalytic disagreement")
    _check(all(counts), "untested depth")
    return dict(direct_cases=cases, padding_cases=4, selector_cases=4,
                shape=(b, d, h), returns=counts, endpoint=result)


if __name__ == "__main__":
    import json
    print(json.dumps(demo(), sort_keys=True, separators=(",", ":")))
