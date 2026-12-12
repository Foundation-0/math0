"""Enumerate all labelled complexes through four vertices and all local fields."""

from itertools import combinations

from chains import add, check_contraction, check_square, contract
from morse import Complex, inequalities, require


def complexes(n):
    """Add cells by dimension. A present cell requires all its faces."""
    available = [s for size in range(2, n+1) for s in combinations(range(n), size)]
    cells = {(i,) for i in range(n)}

    def visit(j):
        if j == len(available):
            yield Complex(cells)
            return
        yield from visit(j + 1)
        s = available[j]
        if all(t in cells for t in combinations(s, len(s) - 1)):
            cells.add(s)
            yield from visit(j + 1)
            cells.remove(s)

    yield from visit(0)


def matchings(k, available):
    """The last remaining cell is either critical or paired with one facet."""
    if not available:
        yield ()
        return
    b = max(available)
    rest = available - {b}
    yield from matchings(k, rest)
    for a in k.d[b]:
        if a in rest:
            for prefix in matchings(k, rest - {a}):
                yield prefix + ((a, b),)


def enumerate_fields(k, totals):
    check_square(k.d)
    betti = k.homology(k.d)["betti"]
    acyclic = {}
    for pairs in matchings(k, set(k.ids)):
        mate = k.partners(pairs)
        order, cycle = k.classify(mate)
        key = frozenset(pairs)
        require(key not in acyclic, "repeated matching")
        acyclic[key] = bool(order)
        if cycle:
            edges = k.graph(mate)
            require(cycle[0] == cycle[-1] and len(cycle) >= 5
                    and all(b in edges[a] for a, b in zip(cycle, cycle[1:])), "cycle")
            totals["cyclic"] += 1
            continue
        counts = k.counts(i for i in k.ids if mate[i] == -1)
        inequalities(counts, betti)
        totals["gradients"] += 1

    # Lookup tests both disjointness and acyclicity of each flipped matching.
    for pairs, valid in acyclic.items():
        if not valid:
            continue
        groups = {}
        mate = k.partners(pairs)
        entries = {i: {} for i in k.ids if mate[i] == -1}
        for path, sign in k.paths(mate):
            groups.setdefault((path[0], path[-1]), []).append(path)
            add(entries[path[0]], {path[-1]: sign})
        delta, p, i, h = contract(k, sorted(pairs))
        require(entries == delta, "path boundary disagrees with unit elimination")
        check_contraction(k, delta, p, i, h)
        for paths in groups.values():
            unique = len(paths) == 1
            totals["unique" if unique else "multiple"] += 1
            for path in paths:
                changed = pairs.difference(zip(path[1::2], path[2::2]))
                changed = changed.union(zip(path[1::2], path[::2]))
                require(len(changed) == len(pairs) + 1 and acyclic[changed] == unique,
                        "reversal disagrees with path count")
                if not unique:
                    totals["cyclic_reversals"] += 1
                elif len(path) > 2:
                    totals["nontrivial_unique"] += 1


def census():
    rows = []
    for n in range(1, 5):
        row = dict(vertices=n, complexes=0, gradients=0, cyclic=0, unique=0,
                   nontrivial_unique=0, multiple=0, cyclic_reversals=0)
        for k in complexes(n):
            row["complexes"] += 1
            enumerate_fields(k, row)
        rows.append(row)
    return rows
