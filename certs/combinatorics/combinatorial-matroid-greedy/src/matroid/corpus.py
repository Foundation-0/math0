"""Deterministic, fully labeled input instances and certificate generation."""

from fractions import Fraction
from itertools import combinations, product

if __name__ == "__main__":
    import sys
    from pathlib import Path
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    __package__ = "matroid"

from .core import (certify_axioms, certify_greedy, dual_table, graphic_rank, greedy_failure,
                   intersection, linear_rank, partition_rank, rank_closure,
                   require, transversal_rank)
from .minors import minor_records
from .obstructions import (FANO_COLUMNS, FANO_DUAL_COLUMNS, NON_PAPPUS_LINES,
                           obstruction_records)


def inputs():
    """Yield names and explicit defining data in ground-set order."""
    for n in range(7):
        for k in range(n + 1):
            yield f"U{k},{n}", {"type": "uniform", "n": n, "k": k}
    yield "U4,8", {"type": "uniform", "n": 8, "k": 4}

    for n in (4, 5):
        yield f"K{n}", {"type": "graphic", "vertices": n,
                         "edges": [list(e) for e in combinations(range(n), 2)]}
    yield "K3,3", {"type": "graphic", "vertices": 6,
                   "edges": [list(e) for e in product(range(3), range(3, 6))]}
    yield "K4-dual", {"type": "cographic", "primal": "K4"}
    yield "T6", {"type": "transversal", "slots": [1, 1, 3, 6, 4, 12]}
    yield "T9", {"type": "transversal", "slots": [1, 3, 2, 6, 4, 12, 8, 24, 16]}
    for name, colors in (("colors4", [0, 1, 2, 2, 1, 0]),
                         ("colors5", [0, 1, 2, 3, 3, 2, 1, 0, 3, 2]),
                         ("bottleneck", [0, 1, 3, 3, 2, 3, 3, 3, 3, 3])):
        yield name, {"type": "partition", "colors": colors}
    for i, colors in enumerate(zip(*PARITY)):
        yield f"coordinate-{i}", {"type": "partition", "colors": list(colors)}
    left = ((1, 0, 0, 0), (2, 0, 0, 0), (1, 0, 0, 0), (-1, 0, 0, 0),
            (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    right = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 0),
             (0, 0, 0, 1), (0, 0, 0, -2), (0, 0, 0, 1))
    for name, p, columns in (("F7", 2, FANO_COLUMNS), ("F7-dual", 2, FANO_DUAL_COLUMNS),
                              ("L3", 3, left), ("L5", 5, FANO_COLUMNS),
                              ("LQ", 0, right)):
        yield name, {"type": "linear", "p": p, "columns": list(map(list, columns))}
    yield "Non-Pappus", {"type": "incidence", "n": 9,
                         "lines": list(map(list, NON_PAPPUS_LINES))}


PARITY = ((0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0))
PAIRS = (
    ("rainbow-K4", "K4", "colors4"),
    ("rainbow-K5", "K5", "colors5"),
    ("triangle-bound", "K5", "bottleneck"),
    ("matching-K4", "T6", "K4"),
    ("matching-K3,3", "T9", "K3,3"),
    ("binary-duals", "F7", "F7-dual"),
    ("mixed-fields", "L3", "LQ"),
    ("binary-quinary", "F7", "L5"),
)


def rank_table(spec, known):
    """Build all restriction ranks from the defining data."""
    def tabulate(n, oracle):
        return tuple(oracle(s) for s in range(1 << n))

    match spec["type"]:
        case "uniform":
            return tabulate(spec["n"], lambda s: min(spec["k"], s.bit_count()))
        case "graphic":
            edges = spec["edges"]
            return tabulate(len(edges), lambda s: graphic_rank(spec["vertices"], edges, s))
        case "cographic":
            # Deleting an independent edge set preserves connectivity.
            ranks = known[spec["primal"]]
            full = len(ranks) - 1
            independent = (s for s in range(full + 1) if ranks[full ^ s] == ranks[-1])
            return rank_closure(full.bit_length(), independent)
        case "partition":
            colors = spec["colors"]
            return tabulate(len(colors), lambda s: partition_rank(colors, s))
        case "transversal":
            slots = spec["slots"]
            return tabulate(len(slots), lambda s: transversal_rank(slots, s))
        case "linear":
            cols = spec["columns"]
            return tabulate(len(cols), lambda s: linear_rank(cols, spec["p"], s))
        case "incidence":
            n = spec["n"]
            lines = {sum(1 << i for i in line) for line in spec["lines"]}
            return rank_closure(n, (s for s in range(1 << n)
                                    if s.bit_count() <= 3 and s not in lines))
        case _:
            raise ValueError("unknown matroid type")


def weight_cases(n):
    yield "tied", [0] * n
    yield "signed", [Fraction((17*i + 2) % 13 - 6, i + 2) for i in range(n)]
    yield "negative", [Fraction(-1 - (i % 4), 3) for i in range(n)]
    yield "close", [1 + Fraction(i, 2**70 + i + 1) for i in range(n)]
    yield "alternating", [(-1)**i * (i + 1) for i in range(n)]


def _duality(name, ranks, dual):
    full = len(ranks) - 1
    require(dual == dual_table(ranks) and dual_table(dual) == ranks, "dual rank identity")
    bases = [s for s, r in enumerate(ranks) if s.bit_count() == r == ranks[-1]]
    complements = {full ^ s for s in bases}
    require(complements == {s for s, r in enumerate(dual) if s.bit_count() == r == dual[-1]},
            "basis complement mismatch")
    return {"kind": "duality", "name": name, "complements": sorted(complements),
            "masks": full + 1}


def records():
    """Emit a complete replay, recomputing every check on every call."""
    tables = {}
    for name, spec in inputs():
        require(name not in tables, "duplicate matroid")
        ranks = tables[name] = rank_table(spec, tables)
        n = (len(ranks) - 1).bit_length()
        yield {"kind": "matroid", "name": name, "definition": spec,
               **certify_axioms(n, ranks)}
        for label, weights in weight_cases(n):
            yield {"kind": "greedy", "name": name, "case": label,
                   **certify_greedy(ranks, weights)}

    for name in ("K4", "F7"):
        yield _duality(name, tables[name], tables[name + "-dual"])
    for name, a, b in PAIRS:
        result = intersection((tables[a], tables[b]))
        if name.startswith("rainbow"):
            require(result["primal"] == tables[a][-1], "no rainbow spanning tree")
        if name in ("mixed-fields", "triangle-bound"):
            require(result["dual"] < min(tables[a][-1], tables[b][-1]), "trivial bound")
        yield {"kind": "intersection", "name": name, "matroids": [a, b], **result}

    coordinates = [f"coordinate-{i}" for i in range(3)]
    gap = intersection([tables[k] for k in coordinates])
    require((gap["primal"], gap["dual"]) == (1, 2), "missing strict gap")
    yield {"kind": "intersection", "name": "parity", "matroids": coordinates,
           "triples": list(map(list, PARITY)), **gap}
    yield greedy_failure()
    yield from obstruction_records()
    yield from minor_records(tables)


if __name__ == "__main__":
    print(sum(1 for _ in records()), "records")
