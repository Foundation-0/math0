"""Single-site source mutations. No disk edits, subprocess failures or timeouts."""

import inspect
import sys
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

import examples
import inference
import markov
import obstructions
import tree
from verify import encode


# Each replacement is applied alone to exactly one function. Use small valid
# inputs with asymmetric tables, nonbinary axes, zeros and observed states.
def elimination():
    return [inference.certify(examples.branch(), {"C": 2}),
            inference.certify(examples.diamond(), {"D": 0})]


def propagation():
    return [tree.certify(examples.branch()), tree.obstruction(examples.chain())]


def independence():
    return [markov.certify(examples.collider()), markov.obstruction()]


def cycles():
    return [obstructions.loopy(examples.ring()), obstructions.broken_rip(examples.ring())]


def smoothing():
    return obstructions.underflow()


def edits():
    # Exhaustive reference, evidence handling and variable elimination.
    yield elimination, inference._enumerate, [
        ("(evidence[v],)", "(0,)"),
        ("(evidence[v],)", "tuple(range(n))"),
        ("z = Fraction(0)", "z = Fraction(1)"),
        ("weight = Fraction(1)", "weight = Fraction(2)"),
        ("index += row[v] * stride", "index += row[v]"),
        ("stride *= cards[v]", "stride *= 1"),
        ("weight *= f.values[index]", "weight += f.values[index]"),
        ("z += weight", "z += 1"),
        ("singles[v][x] += weight", "singles[v][x] += 1"),
        ("table[tuple(row[v] for v in scope)] += weight",
         "table[tuple(row[v] for v in scope)] += 1"),
        ("x / z", "x / (z + 1)"),
    ]
    yield elimination, inference._potentials, [
        ("x == evidence[v]", "x != evidence[v]"),
        ("x == evidence[v]", "x <= evidence[v]"),
        ("if v in evidence:", "if False:"),
        ("yield from model.factors", "yield from model.factors[1:]"),
    ]
    yield elimination, inference._bucket, [
        ("total = 0", "total = 1"),
        ("term = Fraction(1)", "term = Fraction(0)"),
        ("pos * radix + state[axis]", "pos + state[axis]"),
        ("pos * radix + state[axis]", "pos * radix"),
        ("term *= table[pos]", "term += table[pos]"),
        ("term *= table[pos]", "term *= table[~pos]"),
        ("total += term", "total = term"),
        ("total += term", "total = max(total, term)"),
        ("values.append(total)", "values.insert(0, total)"),
    ]
    yield elimination, inference.ve, [
        ("sum(raw.values)", "max(raw.values)"),
        ("sum(raw.values)", "sum(raw.values) + 1"),
        ("x / z", "x * z"),
        ("x / z", "x // z"),
        ("in raw.values)", "in reversed(raw.values))"),
        ("v in query:", "v in query or v in evidence:"),
    ]

    # Clique products, both message directions and separator normalization.
    yield elimination, inference._marginalize, [
        ("values = [0]", "values = [1]"),
        ("value = prod(", "value = sum("),
        ("for f in factors)", "for f in factors[1:])"),
        ("+= value", "= value"),
        ("+= value", "+= 2 * value"),
        ("_index(cards, target, assignment)", "0"),
    ]
    yield elimination, inference.calibrate, [
        ("1 + sum(v in intersections", "sum(v in intersections"),
        ("if require_rip and not rip", "if require_rip and rip"),
        ("local[i].append(f)", "local[i].extend([f, f])"),
        ("inputs = local[i] +", "inputs = local[i][:1] +"),
        ("if k != j]", "if k != j and k > i]"),
        ("if k != j]", "if k != j and k < i]"),
        ("x * y for x, y", "x + y for x, y"),
        ("x * y for x, y", "x for x, y"),
        ("separators.append(mu)", "separators.insert(0, mu)"),
        ("prod(clique_totals) /", "sum(clique_totals) /"),
        ("/ prod(separator_totals)", "* prod(separator_totals)"),
        ("tuple(x / z", "tuple(x / (z + 1)"),
    ]

    # Synchronous scheduling, joint maximizing rows and exhaustive scoring.
    yield propagation, tree._farthest, [
        ("distance = {start: 0}", "distance = {start: 1}"),
        ("distance[node] + 1", "distance[node] + 2"),
    ]
    yield propagation, tree._variable, [
        ("m.sums[i]", "m.maxima[i]"),
        ("m.maxima[i]", "m.sums[i]"),
        ("m.sums[i]", "m.sums[~i]"),
        ("m.maxima[i]", "m.maxima[~i]"),
        ("m.sums[i] for m in incoming", "m.sums[i] for m in incoming[1:]"),
        ("m.maxima[i] for m in incoming", "m.maxima[i] for m in incoming[1:]"),
    ]
    yield propagation, tree._factor, [
        ("sums = [Fraction(0)]", "sums = [Fraction(1)]"),
        ("total = best = weight", "total = best = 1"),
        ("total *= msg.sums", "total += msg.sums"),
        ("best *= msg.maxima", "best += msg.maxima"),
        ("total *= msg.sums", "total *= msg.maxima"),
        ("best *= msg.maxima", "best *= msg.sums"),
        ("k = row[column]", "k = ~row[column]"),
        ("sums[k] += total", "sums[k] += best"),
        ("sums[k] += total", "sums[k] = total"),
        ("maxima[k] = best", "maxima[k] = total"),
        ("best > maxima[k]", "True"),
        ("rows[k] = row", "rows[k] = tuple(0 for _ in row)"),
    ]
    yield propagation, tree._propagate, [
        ("counts.append(len(batch))", "counts.append(len(waiting))"),
        ("pending = waiting", "pending = []"),
        ("if w != v]", "if w == v]"),
    ]
    yield propagation, tree._traceback, [
        ("max(scores)", "min(scores)"),
        ("assignment[y] = value", "assignment[y] = 0"),
        ("assignment[y] = value", "assignment[y] = 1"),
        ("rows[assignment[x]]", "rows[~assignment[x]]"),
    ]
    yield propagation, tree._compare, [
        ("count += 1", "count += 2"),
        ("partition += weight", "partition += 1"),
        ("max(maximum, weight)", "min(maximum, weight)"),
        ("totals[x][i] += weight", "totals[x][i] += 1"),
        ("max(maxima[x][i], weight)", "min(maxima[x][i], weight)"),
    ]
    yield propagation, tree.verify_map, [
        ("score != best", "score > best"),
        ("best = max(", "best = min("),
    ]

    # Test separation enumeration, marginalization and clique inversion.
    yield independence, markov._separations, [
        ("if a < b:", "if a != b:"),
        ("minimum=0", "minimum=3"),
        ("a < b", "a < b and len(a) == 1"),
        ("graph[j].add(i)", "graph[j].add(j)"),
    ]
    yield independence, markov._identities, [
        ("scale // v.denominator", "scale"),
        ("result.get(key, 0)", "result.get(key, 1)"),
        ("result.get(key, 0) + weight", "weight"),
        ("joint * mass", "joint + mass"),
        ("ac(row) * bc(row)", "ac(row) * ac(row)"),
        ("lookup(axes, b + c)", "lookup(axes, b)"),
        ("lookup(axes, a + c)", "lookup(axes, a)"),
        ("mass = context(row)", "mass = 1"),
        ("len(c) == n - 2", "len(c) == n - 1"),
    ]
    yield independence, markov._recover, [
        ("range(len(names))", "range(1, len(names))"),
        ("if row[i]:", "if not row[i]:"),
        ("ratios[row] /=", "ratios[row] *="),
        ("ratios[baseline]", "table[baseline]"),
        ("if not all(pair", "if all(pair"),
        ("if ratio != 1:", "if ratio == 1:"),
        ("reconstructed = prod(", "reconstructed = sum("),
        ('== term["levels"]', '!= term["levels"]'),
    ]
    yield independence, markov.obstruction, [
        ("u ^ v", "u & v"),
        ("0, 0, 0, 1", "0, 0, 0, 0"),
        ("int(x in support), 4", "int(x in support), 3"),
    ]

    # False fixed points, incorrect cycle mass and disappearing messages.
    yield cycles, obstructions.loopy, [
        ("Q(2, 3), Q(1, 3)", "Q(1, 2), Q(1, 2)"),
        ("t[2 * i + j] * m[j]", "t[2 * i + j] * m[i]"),
        ("m[i] * t[2 * i + j]", "m[j] * t[2 * i + j]"),
        ("x * y for x, y", "x + y for x, y"),
        ("prod(edge_totals)", "sum(edge_totals)"),
        ("prod(sum(values)", "sum(sum(values)"),
        ('- exact["A"][0]', '- exact["A"][1]'),
    ]
    yield cycles, obstructions.broken_rip, [
        ("require_rip=False", "require_rip=True"),
        ("left.values[s::2]", "left.values[1-s::2]"),
        ("right.values[2*s:2*s+2]", "right.values[s:s+2]"),
    ]
    yield smoothing, obstructions.underflow, [
        ("n = 60", "n = 59"),
        ("Q(7, 512)", "Q(7, 256)"),
        ("Q(4, 512)", "Q(4, 1024)"),
        ("rescale(step(scaled[-1], binary, f32))", "step(scaled[-1], binary, f32)"),
        ("joint = tuple(x * y", "joint = tuple(x + y"),
        ("f32(x * y)", "f32(x + y)"),
        ("backward = step(backward, kernel, Q)", "backward = backward"),
        ("approx = rescale(step(approx, binary, f32))", "approx = approx"),
    ]


def main():
    seen = set()
    survivors = []
    for probe, function, changes in edits():
        target = sys.modules[function.__module__]
        source = inspect.getsource(function)
        reference = encode(probe())
        for before, after in changes:
            if source.count(before) != 1:
                raise ValueError(f"ambiguous edit in {function.__name__}: {before}")
            mutant = source.replace(before, after)
            if mutant in seen or mutant == source:
                raise ValueError("duplicate or empty mutation")
            seen.add(mutant)
            namespace = vars(target).copy()
            # Compile only edited library code in this checkout, never record data.
            # Isolating a function drops its module's deferred annotations.
            code = "from __future__ import annotations\n" + mutant
            exec(compile(code, "<mutation>", "exec"), namespace)
            with patch.object(target, function.__name__, namespace[function.__name__]):
                try:
                    actual = encode(probe())
                except (ArithmeticError, ValueError) as error:
                    if type(error) not in (ArithmeticError, ValueError):
                        raise
                    continue
                if actual == reference:
                    survivors.append((function.__name__, before, after))
    if survivors or len(seen) != 124:
        raise RuntimeError(f"mutants={len(seen)} survivors={survivors}")
    print(f"killed {len(seen)}/{len(seen)} source mutations")


if __name__ == "__main__":
    main()
