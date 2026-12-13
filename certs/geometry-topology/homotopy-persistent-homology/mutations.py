"""In-memory fault injection directly against the semantic checks."""

from copy import deepcopy
from itertools import combinations

import comparison_check
import topology
from algebra import (check_chain, check_elder, check_maps, check_reduction, check_smith,
                     check_square, check_torsion, require)


def run(data, orders, pairings, comparisons, build_order):
    count = 0

    def reject(test, *args):
        nonlocal count
        try:
            test(*args)
        except ValueError:
            count += 1
        else:
            raise ValueError(f"undetected mutation in {test.__name__}")

    inputs = {r["case"]: r["source"] for r in data["inputs"]}
    for name, source in inputs.items():
        if source["kind"] != "skeleton":
            continue
        faces = source["facets"]
        vertices = sorted({v for f in faces for v in f})
        for i, f in enumerate(faces):
            reject(topology.validate, name, faces[:i] + faces[i+1:], source["topology"])
            reject(topology.validate, name, faces + [f], source["topology"])
            for alt in [f[::-1], [True, *f[1:]], [f[1], *f[1:]],
                        *combinations(vertices, len(f))]:
                if list(alt) != f:
                    reject(topology.validate, name, faces[:i] + [alt] + faces[i+1:], source["topology"])
    facets = count

    for name, key, index, value in (
        ("dunce", "quotient", 0, 2), ("free", "cycle", 1, 5),
        ("sphere", "face_signs", 0, 0), ("rp2", "reversing_walk", 0, 1),
    ):
        bad = deepcopy(inputs[name])
        bad["topology"][key][index] = value
        reject(build_order, name, bad)

    for name in ("rp2", "klein"):
        record = next(s for s in data["chains"] if s["case"] == name and "torsion" in s)
        for key in ("d1", "d2"):
            bad = deepcopy(record)
            bad[key][0][0] += 1
            reject(check_chain, bad, orders[name])
            reject(check_square, bad["d1"], bad["d2"])
        for key in ("z", "w", "dual"):
            bad = deepcopy(record["torsion"])
            bad[key][0] += 1
            reject(check_torsion, bad, record["d1"], record["d2"])
        bad = deepcopy(record["torsion"])
        bad["dual"] = [0]*len(bad["dual"])
        reject(check_torsion, bad, record["d1"], record["d2"])
        bad = deepcopy(record["torsion"])
        bad["w"] = [0]*len(bad["w"])
        reject(check_torsion, bad, record["d1"], record["d2"])
        for key in ("2", "3", "Q"):
            bad = deepcopy(record)
            bad["betti"][key][1] += 1
            reject(check_chain, bad, orders[name])
        bad = deepcopy(record)
        bad["chi"] += 1
        reject(check_chain, bad, orders[name])
        for fault in ("factor", "missing", "singular", "axis"):
            bad = deepcopy(record["smith2"])
            if fault == "factor":
                bad["diagonal"][-1] = 4
            elif fault == "missing":
                del bad["operations"][0]
            elif fault == "singular":
                bad["operations"].append(["r", 0, 0, -1])
            else:
                bad["operations"].append(["x", 0, 1, 1])
            reject(check_smith, bad, record["d2"], *record["counts"][1:])

    # Keep R = DV while deliberately leaving a pivot collision unresolved.
    circle = next(row for row in data["persistence"] if row["case"] == "circle")
    for p in (2, 3):
        bad = deepcopy(circle["fields"][str(p)])
        bad["V"][5] = [[5, 1]]
        bad["R"][5] = [[1, p-1], [2, 1]]
        reject(check_reduction, bad, orders["circle"], p)

    for row in data["persistence"]:
        name = row["case"]
        for key, result in row["fields"].items():
            for field in ("V", "R", "pairs", "bars"):
                bad = deepcopy(result)
                if field in ("R", "V"):
                    next(c for c in bad[field] if c).clear()
                else:
                    bad[field].pop()
                reject(check_reduction, bad, orders[name], int(key))
            reject(check_elder, orders[name], pairings[name][key][1:])

    # Preserve every Betti count but exchange two distinct deaths of H0.
    # An off-diagonal induced rank detects the wrong interval module.
    times = [s for s in data["chains"] if s["case"] == "exact"]
    swapped = [(i, 7-j if j in (3, 4) else j) for i, j in pairings["exact"]["2"]]
    reject(check_maps, times, orders["exact"], swapped, 2)
    reject(check_elder, orders["exact"], swapped)
    for x in ("0", "9"):
        bad = deepcopy(inputs["rips"])
        bad["distances"][0][1] = bad["distances"][1][0] = x
        reject(build_order, "rips", bad)

    for fault in ("epsilon", "inclusion", "matching", "cost", "hall", "endpoint",
                  "essential", "first", "rounded_sum"):
        bad = deepcopy(data["comparisons"][0])
        loop = bad["bottleneck"]["2"][1]
        if fault == "epsilon":
            bad["epsilon"] = "0"
        elif fault == "inclusion":
            bad["interleaving"]["rips"][0][2] += 1
        elif fault == "matching":
            loop["matching"][0] = loop["matching"][1]
        elif fault == "cost":
            loop["cost"] = "0"
        elif fault == "hall":
            loop["strict_hall"] = [[], []]
        elif fault == "endpoint":
            loop["right"][0][0] = "0"
        elif fault == "essential":
            matching = bad["bottleneck"]["2"][0]["matching"]
            matching[0], matching[1] = matching[1], matching[0]
        elif fault == "first":
            bad["obstruction"]["first_dead"]["3"]["stepwise"] = 2
        else:
            bad["obstruction"]["sums_before_rounding"][0] = "1"
        reject(comparison_check.validate, *comparisons, bad)
    require(facets > 0 and count > facets, "missing mutation tests")
    print(f"python_mutations_rejected={count} facet_mutations={facets}")
