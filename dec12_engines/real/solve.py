"""Certified box search for sparse exponential polynomials over Q."""

import argparse
from collections import deque
from fractions import Fraction as Q
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from algebra import (binary_homogeneous_graph, derivative, dot, independent_equations, kernel, parse,
                     relations, rref, substitute)
from intervals import I, evaluate, krawczyk, point


def rational(x):
    if type(x) not in (int, str, Q):
        raise ValueError("use integers or rational strings for endpoints")
    return Q(x)


def prepare(problem):
    if not isinstance(problem, dict) or set(problem) - {"box", "eq", "gt", "ge"}:
        raise ValueError("expected a box with eq, gt or ge constraints")
    box = tuple(I(rational(a), rational(b)) for a, b in problem["box"])
    n = len(box)
    if not n:
        raise ValueError("empty coordinate list")
    polys = [[parse(f, n) for f in problem.get(kind, [])] for kind in ("eq", "gt", "ge")]
    return box, polys


def signs(box, gt, ge):
    """-1 impossible, 0 undecided, 1 throughout."""
    state = 1
    for group, strict in ((gt, True), (ge, False)):
        for p in group:
            v = evaluate(p, box)
            if v.hi < 0 or (strict and v.hi == 0):
                return -1
            if v.lo < 0 or (strict and v.lo == 0):
                state = 0
    return state


def origin_order(f, x):
    """Taylor certificate on an entire interval containing zero."""
    if x.outside():
        return None
    for order in range(9):
        if evaluate(f, (point(Q(0)),)) != point(Q(0)):
            return order if order and evaluate(f, (x,)).outside() else None
        f = derivative(f, 0)
    return None


def solve(problem, *, max_nodes=2048, depth=40):
    original, (eq, gt, ge) = prepare(problem)
    n = len(original)
    homogeneous = n == 2 and binary_homogeneous_graph(eq)
    rows, lower, eq = relations(eq, n)
    columns = kernel(rows, n)
    m = len(columns)
    pivots = rref(rows)
    domain = tuple(x for i, x in enumerate(original) if i not in pivots)
    eq = list(independent_equations(substitute(f, columns) for f in eq))
    _, _, eq = relations(eq, m)  # log rows may coincide on the chart
    gt = [substitute(f, columns) for f in gt]
    ge = [substitute(f, columns) for f in ge]
    # A free-coordinate search must also satisfy the eliminated box faces.
    for i in pivots:
        ge.extend(substitute(parse(expr, n), columns)
                  for expr in (f"x{i}-({original[i].lo})", f"({original[i].hi})-x{i}"))
    jac = [[derivative(f, i) for i in range(m)] for f in eq]
    roots, unresolved, cuts, nodes = [], 0, 0, 0
    stack = deque([(domain, 0)])

    def record(x, kind, **details):
        lifted = tuple(dot(row, x) for row in zip(*columns)) if m else (point(Q(0)),) * n
        lo = max(lower, int(any(v.outside() for v in lifted)))
        # On a rational line x = u t such a graph has exp(x_j) = a_j t^d.
        # A relation with nonzero coefficient sum would make t algebraic,
        # contradicting Schanuel for t != 0. A zero sum forces x0 = x1.
        if homogeneous and (lifted[0] + -lifted[1]).outside():
            lo = 2
        hi = lo if all(v.width == 0 for v in lifted) else m
        enclosure = [[str(v.lo), str(v.hi)] for v in lifted]
        if all(v.width == 0 for v in lifted) and any(r["box"] == enclosure for r in roots):
            return
        roots.append(dict(kind=kind, box=enclosure, differential_rank=[lo, hi], **details))

    while stack and nodes < max_nodes:
        box, level = stack.popleft()
        nodes += 1
        if signs(box, gt, ge) < 0 or any(evaluate(f, box).outside() for f in eq):
            cuts += 1
            continue
        if m == 0:
            if signs(box, gt, ge) == 1 and not eq:
                record(box, "linear")
            else:
                unresolved += 1
            continue
        if m == 1 and eq:
            order = origin_order(eq[0], box[0])
            if order:
                origin = (point(Q(0)),)
                if any(evaluate(f, origin) != point(Q(0)) for f in eq[1:]) or signs(origin, gt, ge) < 0:
                    cuts += 1
                else:
                    record(origin, "tangent" if order > 1 else "simple", order=order)
                continue
        if len(eq) == m:
            step = krawczyk(box, eq, jac)
            if step is not None:
                image, rho, unique = step
                if any(x.hi < y.lo or y.hi < x.lo for x, y in zip(box, image)):
                    cuts += 1
                    continue
                inner = tuple(I(max(x.lo, y.lo), min(x.hi, y.hi)) for x, y in zip(box, image))
                if unique:
                    # Existence on the parent persists under root-preserving
                    # contractions, even if a later image protrudes slightly.
                    for _ in range(10):
                        if max(x.width for x in inner) < Q(1, 2**48):
                            break
                        nxt = krawczyk(inner, eq, jac)
                        if nxt is None:
                            break
                        inner = tuple(I(max(x.lo, y.lo), min(x.hi, y.hi))
                                      for x, y in zip(inner, nxt[0]))
                    sign = signs(inner, gt, ge)
                    if sign == 1:
                        record(inner, "simple", contraction=str(rho))
                        continue
                    if sign == -1:
                        cuts += 1
                        continue
                if 2 * max(x.width for x in inner) < max(x.width for x in box):
                    stack.appendleft((inner, level))
                    continue
        c = tuple(point(x.mid) for x in box)
        if signs(c, gt, ge) == 1 and all(evaluate(p, c) == point(Q(0)) for p in eq):
            record(c, "witness")
            unresolved += 1  # existence only, no uniqueness claim
            break
        j = max(range(m), key=lambda i: box[i].width)
        if level >= depth or not box[j].width:
            unresolved += 1
            continue
        x = box[j]
        for half in (I(x.mid, x.hi), I(x.lo, x.mid)):
            stack.append((box[:j] + (half,) + box[j+1:], level + 1))
    unresolved += len(stack)
    return dict(status="sat" if roots else "unknown" if unresolved else "unsat",
                roots=roots, relations=rows, reduced_dimension=m, boxes=nodes,
                excluded=cuts, unresolved=unresolved)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("system", help="JSON with box, eq, gt, ge")
    parser.add_argument("--nodes", type=int, default=2048)
    parser.add_argument("--complete", action="store_true", help="unbounded first-order fallback")
    args = parser.parse_args()
    data = json.loads(args.system)
    answer = solve(data, max_nodes=args.nodes)
    if args.complete and answer["status"] == "unknown":
        from theory import sentence, decide
        answer["status"] = "sat" if decide(sentence(*prepare(data))) else "unsat"
        answer["method"] = "first-order"
    print(json.dumps(answer, indent=2))
