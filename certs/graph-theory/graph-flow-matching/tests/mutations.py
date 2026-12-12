"""Source mutation tests. Only a changed certificate verdict kills a mutant."""

from collections import Counter, defaultdict
from copy import deepcopy
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "tests"))

from common import Invalid
from corrupt import corruptions
from verify import CORPUS, read, verify


# Each entry gives one unique source span followed by independent replacements.
# These implement guard deletions, boundary faults and mathematical errors.
CHANGES = {
    "flow": {
        "max_flow": (
            ("not (left & right) and len(left) + len(right) == n",
             "not (left & right)", "len(left | right) == n"),
            ("s in left and t in right", "s in left", "t in right"),
            ("0 <= f <= c", "f <= c", "0 <= f", "0 < f <= c", "0 <= f < c"),
            ("net[u] += amount", "net[u] -= amount"),
            ("net[v] -= amount", "net[v] += amount"),
            ("u in side and v not in side", "u in side", "v not in side",
             "v in side and u not in side", "(u in side) != (v in side)"),
            ("all(b == 0 for v, b in enumerate(net) if v not in (s, t))",
             "True", "all(b == 0 for b in net)"),
            ("net[s] == value and net[t] == -value", "True", "net[t] == value"),
            ("_outgoing(arcs, caps, left) == value", "_outgoing(arcs, flow, left) == value",
             "_outgoing(arcs, caps, left) >= value"),
        ),
        "circulation": (
            ("a <= f <= b", "a <= f", "f <= b", "a < f <= b", "a <= f < b"),
            ("not any(_balances(n, arcs, flow))", "sum(_balances(n, arcs, flow)) == 0"),
        ),
        "hoffman": (
            ("a <= b for a, b", "True for a, b", "a < b for a, b"),
            ("_outgoing(arcs, lower, right)", "_outgoing(arcs, lower, left)",
             "_outgoing(arcs, upper, right)"),
            ("_outgoing(arcs, upper, left)", "_outgoing(arcs, upper, right)",
             "_outgoing(arcs, lower, left)"),
            ('incoming == rational(r["incoming"])', "True"),
            ('outgoing == rational(r["outgoing"])', "True"),
            ("incoming > outgoing", "incoming >= outgoing", "incoming < outgoing"),
        ),
        "augmentation": (
            ("min(residual[e] for e in steps)", "max(residual[e] for e in steps)",
             "residual[steps[0]]"),
            ("residual[u, v] -= delta", "residual[u, v] += delta"),
            ("residual[v, u] += delta", "residual[v, u] = 0"),
            ("delta == rational(amount)", "True"),
            ("total += delta", "total = delta"),
            ('total == rational(r["total"])', "True"),
            ("total <= optimum", "total < optimum", "total == optimum"),
        ),
        "drift": (
            ("gap == 1 and not any(internal)", "gap == 0 and not any(internal)",
             "not any(internal)"),
            ("sum(map(abs, internal)) == 1", "sum(internal) == 1", "True"),
            ('">f" if bits == 32 else ">d"', '">d"'),
            ("rounded(balance[v] - rounded(f))", "balance[v] - rounded(f)"),
            ("cut == rounded(value)", "True", "cut == value"),
        ),
    },
    "matching": {
        "hall": (
            ("(a, b) in available or (b, a) in available", "True", "(a, b) in available"),
            ("a not in used and b not in used", "a not in used", "b not in used"),
            ("(u in left) != (v in left)", "True", "(u in left) == (v in left)"),
            ("2 * size == n,", "2 * size <= n,", "size == n,"),
        ),
        "hall_obstruction": (
            ("subset <= left", "True", "subset < left"),
            ("if u in subset}", "if u in left}"),
            ("neighbors.update(u for u, v in graph if v in subset)", "pass"),
            ('vertices(record["neighbors"], n) == neighbors',
             'vertices(record["neighbors"], n) <= neighbors'),
            ("len(neighbors) < len(subset)", "len(neighbors) <= len(subset)",
             "len(neighbors) < len(left)"),
        ),
        "konig": (
            ("u in cover or v in cover", "True", "u in cover", "v in cover"),
            ("len(cover) == size", "len(cover) >= size"),
        ),
        "tutte_berge": (
            ("set(range(n)) - barrier", "set(range(n))"),
            ("len(component) % 2", "len(component) % 2 == 0", "len(component) > 1"),
            ("{frozenset(vertices(c, n)) for c in claimed} == expected", "True"),
            ('n + len(barrier) - len(groups["odd"])', 'n - len(groups["odd"])',
             'n - len(barrier) - len(groups["odd"])', 'n + len(barrier) - len(groups["even"])'),
            ("2 * size == n +", "2 * size <= n +"),
        ),
        "fractional": (
            ("degree[a] += weight", "degree[a] += 2 * weight"),
            ("degree[b] += weight", "degree[b] += 2 * weight"),
            ("y[a] + y[b] >= 1", "True", "y[a] + y[b] > 1"),
            ("v <= 1 for v in degree", "v <= 2 for v in degree", "v < 1 for v in degree"),
            ("sum(x) == sum(y)", "sum(x) <= sum(y)", "sum(x) == sum(y) / 2"),
        ),
    },
    "connectivity": {
        "menger_edge": (
            ("separator <= graph", "separator == graph", "separator.isdisjoint(graph)"),
            ("remaining = graph - separator", "remaining = graph"),
            ("t not in _reachable(remaining, s)", "True"),
            ("len(paths) == len(separator)", "len(paths) <= len(separator)"),
            ("path[0] == s and path[-1] == t", "True", "path[0] == t and path[-1] == s"),
            ("links <= graph", "True"),
            ("used.isdisjoint(resources)", "True"),
            ("else links", "else set(path[1:-1])"),
        ),
        "menger_vertex": (
            ("s not in separator and t not in separator", "s not in separator",
             "t not in separator"),
            ("u not in separator and v not in separator", "u not in separator",
             "v not in separator"),
            ("set(path[1:-1]) if vertex_mode", "set(path) if vertex_mode",
             "set(path[1:-1]) if False"),
        ),
        "gomory_hu": (
            ("c >= 0 for c in cap", "c > 0 for c in cap"),
            ("(u in side) != (v in side)", "(u in side) == (v in side)", "u in side"),
            ("cut == weight", "True"),
            ("abs(f) <= c", "f <= c", "abs(f) < c"),
            ("balance[u] += f", "balance[u] -= f"),
            ("balance[v] -= f", "balance[v] += f"),
            ("balance[s] -= weight", "balance[s] += weight"),
            ("balance[t] += weight", "balance[t] -= weight"),
            ("not any(balance)", "sum(balance) == 0"),
            ("min(minimum[u], weight)", "max(minimum[u], weight)", "minimum[u]", "weight"),
            ("values[index] == minimum[t]", "values[index] >= minimum[t]"),
            ("index += 1", "index += 0"),
        ),
    },
}


def challenges():
    """Additional boundary probes in which the targeted check stands alone."""
    empty = dict(kind="max_flow", n=3, s=0, t=2, S=[0, 1], T=[2], edges=[],
                 flow=[], capacities=[], value=0)
    yield False, dict(empty, S=[0])
    yield False, dict(empty, T=[1, 2])
    yield False, dict(empty, S=[], T=[0, 1, 2])
    yield False, dict(empty, S=[0, 1, 2], T=[])
    yield False, dict(empty, edges=[[0, 2]], capacities=[1], flow=[0])
    yield False, dict(empty, edges=[[0, 2]], capacities=[1], flow=[0], value=1)
    yield False, dict(empty, edges=[[0, 1], [1, 0]], capacities=[1, 1], flow=[-1, -1])
    yield False, dict(empty, edges=[[0, 1], [1, 0]], capacities=[1, 1], flow=[2, 2])
    yield False, dict(empty, edges=[[1, 2]], capacities=[1], flow=[1], n=4,
                      t=3, S=[0, 1, 2], T=[3])
    yield False, dict(kind="circulation", n=2, edges=[[1, 0], [0, 1]], lower=[0, 0],
                      upper=[1, 1], flow=[2, 2])
    obstruction = dict(kind="hoffman", n=2, edges=[[1, 0], [0, 1]], S=[0], T=[1],
                       incoming=2, outgoing=1, lower=[2, 0])
    yield False, dict(obstruction, upper=[1, 1])
    yield True, dict(obstruction, upper=[4, 1])
    for line in CORPUS.read_bytes().splitlines():
        r = read(line)
        if r["kind"] == "drift" and r["fault"] == "gap":
            yield False, dict(r, capacities=r["flow"])
            yield False, dict(r, capacities=[2], flow=[1], value=1)
        if r["kind"] == "drift" and r["fault"] == "conservation":
            yield False, dict(r, flow=[r["flow"][0], 0, 0, r["flow"][0]],
                              capacities=[r["flow"][0], 0, 0, r["flow"][0]], value=r["flow"][0])
    # Both rounded terminal sums agree with the rounded cut but lose two
    # separately added units. Rounding the stated exact value keeps them.
    big = 2**24
    yield False, dict(kind="drift", bits=32, fault="gap", n=5, s=0, t=4, S=[0],
                      T=[1, 2, 3, 4], value=big + 2,
                      edges=[[0, 4], [0, 1], [1, 4], [0, 2], [2, 4], [0, 3]],
                      capacities=[big, 1, 1, 1, 1, 1], flow=[big, 1, 1, 1, 1, 0])
    hall = dict(kind="hall", n=4, left=[0, 1], matching=[[0, 2], [1, 3]],
                edges=[[0, 2], [1, 3], [0, 3]])
    yield True, dict(hall, matching=[[2, 0], [1, 3]])
    yield False, dict(hall, matching=[[0, 3], [1, 2]])
    yield False, dict(hall, matching=[[0, 2], [0, 3]])
    yield False, dict(hall, matching=[[0, 3], [1, 3]])
    yield False, dict(hall, left=[0, 2])
    yield False, dict(hall, kind="konig", cover=[1, 2])
    yield False, dict(hall, kind="konig", cover=[0, 1, 2])
    defect = dict(kind="hall_obstruction", n=4, left=[0, 1], subset=[0, 1],
                  edges=[[2, 0], [2, 1]], neighbors=[2])
    yield True, defect
    yield False, dict(defect, subset=[3], neighbors=[])
    yield False, dict(defect, subset=[1])
    triangle = dict(kind="fractional", n=3, matching=[[0, 1]], edges=[[0, 1], [1, 2], [2, 0]],
                    barrier=[], odd=[[0, 1, 2]], even=[], weights=["1/2"] * 3, prices=["1/2"] * 3)
    yield False, dict(triangle, prices=[1, "1/2", 0])
    yield False, dict(triangle, weights=[1, "1/2", 0])
    yield False, dict(triangle, weights=["1/3"] * 3)
    route = dict(kind="menger_edge", n=4, s=0, t=3, edges=[[0, 1], [1, 3]],
                 paths=[[0, 1, 3]], separator=[[0, 1]])
    yield False, dict(route, paths=[])
    yield False, dict(route, paths=[[0, 2, 3]])
    yield False, dict(route, paths=[[0, 1, 3], [0, 2, 3]], separator=[[0, 1], [1, 3]],
                      edges=[[0, 1], [1, 3], [0, 2], [2, 3]])
    for hub in (0, 3):
        yield True, dict(route, kind="menger_vertex", s=1, t=2, edges=[[1, hub], [hub, 2]],
                         paths=[[1, hub, 2]], separator=[hub])
    yield False, dict(route, kind="menger_vertex", separator=[0])
    yield False, dict(route, kind="menger_vertex", separator=[3])
    yield False, dict(kind="menger_vertex", n=7, s=0, t=6, separator=[1, 2],
                      edges=[[0, 1], [1, 3], [0, 2], [2, 3], [3, 4], [3, 5], [4, 6], [5, 6]],
                      paths=[[0, 1, 3, 4, 6], [0, 2, 3, 5, 6]])
    yield False, dict(kind="gomory_hu", n=2, tree=[[0, 1]], edges=[[0, 1]],
                      capacities=[2], weights=[1], flows=[[1]], values=[1])
    # Overload a negative signed arc on a circulation inside a minimum cut.
    yield False, dict(kind="gomory_hu", n=3, tree=[[0, 1], [1, 2]],
                      edges=[[0, 1], [1, 2], [2, 0]], capacities=[1, 1, 1],
                      weights=[2, 2], flows=[[0, -2, -2], [-1, 1, -1]], values=[2, 2, 2])


def accepts(check, record):
    try:
        check(record)
    except Invalid:
        return False
    return True


def probes():
    result = defaultdict(list)
    for expected, record in challenges():
        if accepts(verify, record) != expected:
            raise RuntimeError(f"wrong baseline verdict for {record}")
        result[record["kind"]].append((expected, record))
    for line in sorted(CORPUS.read_bytes().splitlines(), key=len):
        record = read(line)
        group = result[record["kind"]]
        group.append((True, record))
        if len(line) < 500:
            for bad in corruptions(record):
                if accepts(verify, bad):
                    raise RuntimeError("accepted baseline corruption")
                group.append((False, bad))
    return result


def main():
    cases = probes()
    killed = Counter()
    survivors = []
    for module, groups in CHANGES.items():
        path = ROOT / "src" / f"{module}.py"
        original = path.read_text(encoding="utf-8")
        seen = set()
        for kind, changes in groups.items():
            for old, *replacements in changes:
                if original.count(old) != 1:
                    raise RuntimeError(f"expected a unique mutation site for {old!r}")
                for new in replacements:
                    mutant = original.replace(old, new)
                    if mutant in seen or mutant == original:
                        raise RuntimeError(f"duplicate mutation at {old!r}")
                    seen.add(mutant)
                    namespace = {"__name__": module}
                    # Compile only the local verifier with a fixed edit from the table.
                    exec(compile(mutant, str(path), "exec"), namespace)
                    for expected, record in cases[kind]:
                        if accepts(namespace["verify"], deepcopy(record)) != expected:
                            killed["false_reject" if expected else "false_accept"] += 1
                            break
                    else:
                        survivors.append((kind, old, new))
    total = sum(killed.values()) + len(survivors)
    print(f"mutants={total} killed={sum(killed.values())} survivors={len(survivors)} "
          f"false_accept={killed['false_accept']} false_reject={killed['false_reject']}")
    if survivors or total < 100:
        raise RuntimeError(f"mutation suite failed {survivors}")


if __name__ == "__main__":
    main()
