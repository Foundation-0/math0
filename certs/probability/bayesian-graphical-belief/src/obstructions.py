"""Counterexamples with independently checkable equalities and inequalities."""
import sys
from fractions import Fraction as Q
from math import prod
from pathlib import Path
from struct import pack, unpack

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from inference import brute_force, calibrate, ve


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def normalize(values):
    total = sum(values)
    return tuple(x / total for x in values)


def exact_cycle(model):
    z, post = brute_force(model, {})
    jt = calibrate(model, {})
    zv, query = ve(model, ("A",), {}, tuple(model.cards))
    require(z == zv == jt["z"] and post == jt["marginals"] and query.values == post["A"],
            "cycle reference inference disagrees")
    return z, post


def loopy(model):
    """One positive, nonuniform fixed point on a ferromagnetic four-cycle."""
    z, exact = exact_cycle(model)
    m = (Q(2, 3), Q(1, 3))
    incoming = {v: [] for v in model.cards}
    edge_totals = []
    for f in model.factors:
        a, b = f.scope
        t = f.values
        # Each node has degree two, so its cavity message is the other incoming one.
        ab = normalize([sum(m[i] * t[2 * i + j] for i in range(2)) for j in range(2)])
        ba = normalize([sum(t[2 * i + j] * m[j] for j in range(2)) for i in range(2)])
        require(ab == ba == m, "message is not fixed")
        incoming[b].append(ab)
        incoming[a].append(ba)
        edge_totals.append(sum(t[2 * i + j] * m[i] * m[j]
                               for i in range(2) for j in range(2)))
    require(all(len(v) == 2 for v in incoming.values()), "expected degree two")
    nodes = {v: tuple(x * y for x, y in zip(*messages))
             for v, messages in incoming.items()}
    beliefs = {v: normalize(values) for v, values in nodes.items()}
    bethe = prod(edge_totals) / prod(sum(values) for values in nodes.values())
    gap = beliefs["A"][0] - exact["A"][0]
    require(z == 1297 and bethe == 1296 and gap == Q(3, 6485),
            "missing cycle correction")
    return {"fixed_message": m, "directed_updates": 2 * len(model.factors),
            "fixed_point_residual": Q(0), "beliefs": beliefs, "exact": exact,
            "z": z, "bethe": bethe, "gap_a0": gap}


def broken_rip(model):
    """Cut a cycle into a path by silently making a second copy of A."""
    z, post = exact_cycle(model)
    bags = tuple(f.scope for f in model.factors)
    edges = ((0, 1), (1, 2), (2, 3))
    try:
        calibrate(model, {}, bags, edges)
    except ValueError:
        pass
    else:
        raise ArithmeticError("accepted disconnected occurrences of A")
    bad = calibrate(model, {}, bags, edges, require_rip=False)
    require(not bad["rip"], "missing RIP violation")
    for (i, j), sep in zip(edges, bad["separators"], strict=True):
        left, right = bad["beliefs"][i], bad["beliefs"][j]
        require(left.scope[-1:] == right.scope[:1] == sep.scope, "unexpected separator")
        for s in range(2):
            require(sum(left.values[s::2]) == sep.values[s] == sum(right.values[2*s:2*s+2]),
                    "local inconsistency")
    gap = bad["marginals"]["A"][0] - post["A"][0]
    require(gap != 0 and bad["z"] != z and bad["z"] == bad["quotient"],
            "missing local/global distinction")
    return {"cliques": bags, "edges": edges, "rip": bad["rip"], "disconnected": "A",
            "separator_residual": Q(0), "path_z": bad["z"], "z": z,
            "separators": [s.values for s in bad["separators"]],
            "beliefs": [b.values for b in bad["beliefs"]],
            "path_post": bad["marginals"], "exact": post, "gap_a0": gap}


def f32(value):
    """Round to binary32; exact arithmetic outside this one experiment."""
    return unpack(">f", pack(">f", value))[0]


def bits(value):
    return unpack(">I", pack(">f", value))[0]


def step(vector, kernel, rounded):
    return tuple(rounded(rounded(vector[0] * kernel[0][j]) +
                         rounded(vector[1] * kernel[1][j])) for j in range(2))


def rescale(vector):
    total = f32(sum(vector))
    require(total > 0, "lost scaled message")
    return tuple(f32(x / total) for x in vector)


def underflow():
    """Unnormalized two-state HMM with a left eigenvalue of 1/64."""
    n = 60
    initial = (Q(2, 3), Q(1, 3))
    kernel = ((Q(7, 512), Q(2, 512)), (Q(2, 512), Q(4, 512)))
    binary = tuple(tuple(map(f32, row)) for row in kernel)
    raw = tuple(map(f32, initial))
    first_zero = None
    forward, scaled = [initial], [raw]
    for t in range(1, n + 1):
        raw = step(raw, binary, f32)
        if sum(raw) == 0 and first_zero is None:
            first_zero = t
        forward.append(step(forward[-1], kernel, Q))
        scaled.append(rescale(step(scaled[-1], binary, f32)))

    z = sum(forward[-1])
    require(z == Q(1, 64 ** n) and raw == (0, 0), "unexpected partition")
    backward, approx = (Q(1), Q(1)), (1.0, 1.0)
    smooth, errors = [], []
    for t in range(n, -1, -1):
        joint = tuple(x * y for x, y in zip(forward[t], backward))
        require(sum(joint) == z, "inconsistent forward and backward messages")
        posterior = normalize(joint)
        estimate = rescale(tuple(f32(x * y) for x, y in zip(scaled[t], approx)))
        smooth.append(list(map(bits, estimate)))
        errors.extend(abs(x - Q(y)) for x, y in zip(posterior, estimate))
        if t == n // 2:
            midpoint = posterior
        if t:
            # The transition/emission kernel is symmetric.
            backward = step(backward, kernel, Q)
            approx = rescale(step(approx, binary, f32))
    require(max(errors) < Q(1, 2**22), "inaccurate rescaled smoothing")
    return {"steps": n, "initial": initial, "kernel": kernel, "z": z,
            "midpoint": midpoint, "terminal": normalize(forward[-1]),
            "max_scaled_error": max(errors),
            "binary32": {"first_zero": first_zero, "zero_over_zero": "NaN",
                         "smoothed_bits": list(reversed(smooth))}}
