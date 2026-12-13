"""Negative controls on the mathematical predicates, before any byte checks."""

from copy import deepcopy

import checker
import rounding


def run(graphs, data):
    attempted = killed = 0

    def reject(reason, check, *args):
        nonlocal attempted, killed
        attempted += 1
        try:
            check(*args)
        except ValueError as exc:
            if reason not in str(exc):
                raise ValueError(f"expected {reason}, got {exc}") from exc
            killed += 1
        else:
            raise ValueError(f"surviving mutation for {reason}")

    for invalid in (False, True, None):
        reject("invalid certificate scalar", checker.exact_fields, {"waves": [invalid]})

    for row in data["graphs"]:
        graph = graphs[row["name"]]
        bad = deepcopy(row)
        bad["laplacian"][0][0] += 1
        reject("incorrect Laplacian", checker.graph_data, graph, bad)
        bad = deepcopy(row)
        bad["canonical"][0] += 1
        reject("canonical divisor", checker.graph_data, graph, bad)
        reject("incorrect genus", checker.graph_data, graph, dict(row, genus=graph.g+1))

    for row in data["classes"]:
        graph = graphs[row["graph"]]
        bad = deepcopy(row)
        bad["waves"][-1] = -1
        reject("class burn", checker.class_row, graph, bad)
    for row in data["orientations"]:
        graph = graphs[row["graph"]]
        bad = deepcopy(row)
        bad["divisor"][0] += 1
        reject("orientation divisor", checker.obstruction, graph, bad)

    for pair in data["ranks"]:
        graph, q = graphs[pair["graph"]], pair["q"]
        for side in ("left", "right"):
            row = pair[side]
            d, r = row["divisor"], row["rank"]
            bad = deepcopy(row["blocker"])
            bad["reduced"][q] += 1
            reject("wrong representative", checker.reduction, graph, q,
                   checker.remove(graph, d, bad["chips"], r+1), bad)
            bad = dict(row["blocker"], chips=row["blocker"]["chips"] + [q])
            reject("invalid removal", checker.rank, graph, q, dict(row, blocker=bad))
            if r < 0:
                continue
            reject("incomplete lower bound", checker.rank, graph, q, dict(row, wins=row["wins"][1:]))
            if len(row["wins"]) > 1:
                repeated = row["wins"].copy()
                repeated[1] = repeated[0]
                reject("repeated or unordered removal", checker.rank, graph, q,
                       dict(row, wins=repeated))
            # Overfire one non-root vertex by more than the entire residual degree.
            if graph.n > 1:
                for chips, f in row["wins"]:
                    bad = f.copy()
                    bad[(q+1) % graph.n] += sum(d) - r + 1
                    reject("losing script", checker.win, graph, q, d, r, chips, bad)
        other = pair["right"]["divisor"].copy()
        other[0] += 1
        reject("dual divisor", checker.pair, graph, dict(pair, right=dict(pair["right"], divisor=other)))

    cycle = deepcopy(data["greedy"][0])
    cycle["states"][1] = [2, -2]
    reject("greedy step", checker.cycle, graphs[cycle["graph"]], cycle)
    record = data["rounding"][0]["elimination"]
    for field in ("script", "rounded_script", "residual", "condition_inf"):
        bad = deepcopy(record)
        bad[field][-1] += 1
        reject("incorrect" if field != "residual" else "missing debt", rounding.verify, bad)
    for i in range(9):
        for bit in range(32):
            bad = deepcopy(record)
            bad["binary32_words"][i] ^= 1 << bit
            reject("binary32", rounding.verify, bad)
    checker.require(attempted == 17393, "certificate mutation inventory")
    return killed, attempted
