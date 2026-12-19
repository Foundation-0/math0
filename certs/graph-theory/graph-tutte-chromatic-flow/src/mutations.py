"""Negative controls use the same predicates as the positive certificates."""

from copy import deepcopy

from algebra import Invalid, require
from certificates import (POINTS, check_activity, check_all_five, check_counts, check_dual,
                          check_embedding, check_equivalent, check_factors, check_flow, check_minor,
                          check_sample, compare_maps, polynomial)
from drift import witness


def run(graphs, rows, pairs, snark, vectors):
    killed = 0

    def reject(reason, function, *args):
        nonlocal killed
        try:
            function(*args)
        except Invalid as exc:
            require(str(exc).startswith(reason), f"wrong rejection for {reason}: {exc}")
            killed += 1
        else:
            raise Invalid(f"missed mutation for {reason}")

    # Increment each stored coefficient, direct count and map count in isolation.
    for row in rows.values():
        t = polynomial(row)
        c, m = row["components"], len(row["edges"])
        rank = row["n"] - c
        for ij, a in t.items():
            reject("incorrect trees", check_counts, {**t, ij: a+1}, row["counts"], m)
        for key in POINTS:
            counts = row["counts"].copy()
            counts[key] += 1
            reject(f"incorrect {key}", check_counts, t, counts, m)
        for sample in row["samples"]:
            for key, reason in (("chi", "chromatic"), ("phi", "flow")):
                reject(reason, compare_maps, t, c, rank, m-rank, row["chi"], row["phi"],
                       {**sample, key: sample[key]+1})

    # Every edge of Petersen has distinct endpoints. Changing just one
    # residue either creates a zero or destroys conservation at both ends.
    for vector in vectors:
        for i, label in enumerate(vector):
            for replacement in range(5):
                if replacement != label:
                    modified = vector.copy()
                    modified[i] = replacement
                    reason = "flow conservation" if replacement else "invalid nonzero"
                    reject(reason, check_flow, graphs["Petersen"], 5, modified)

    triangle = rows["C3"]
    t = polynomial(triangle)
    reject("activity mismatch", check_activity, graphs["C3"], {**t, (0, 1): 2})
    reject("activity mismatch", check_activity, graphs["B2"], t)

    s = triangle["samples"][2]
    for key, bad, reason in (
            ("colours", [0, 0, 2], "monochromatic"), ("colours", [0, 1, 3], "invalid palette"),
            ("colours", None, "missing"), ("flow", [1, 1, 2], "flow conservation"),
            ("flow", [0, 0, 0], "invalid nonzero"), ("flow", [1, 1], "invalid nonzero"),
            ("flow", None, "missing")):
        reject(reason, check_sample, graphs["C3"], 3, {**s, key: bad})
    m = rows["mixed"]
    factors = polynomial(m), m["chi"], m["phi"], m["bridges"], m["loops"]
    for i, reason in enumerate(("identical chromatic", "identical flow", "bridge", "loop"), 1):
        bad = list(factors)
        bad[i] = [1] if i < 3 else []
        reject(reason, check_factors, *bad)

    faces = deepcopy(next(p["faces"] for p in pairs if p["primal"] == "cube"))
    reject("spherical", check_embedding, graphs["cube"], graphs["octahedron"], faces[:-1])
    reject("dual edge", check_embedding, graphs["cube"], graphs["K33"], faces)
    faces[0].reverse()
    reject("invalid or repeated", check_embedding, graphs["cube"], graphs["octahedron"], faces)
    reject("dual swap", check_dual, rows["cube"], rows["prism"])
    reject("dual specialization", check_dual, rows["cube"], {**rows["octahedron"], "phi": [1]})
    reject("non-isomorphism", check_equivalent, graphs, rows, ("straight", "straight"), True)
    reject("cut vertex", check_equivalent, graphs, rows, ("barbell",), True)
    reject("equivalence", check_equivalent, graphs, rows, ("straight", "cube"), True)
    parts = deepcopy(snark["K5_branches"])
    parts[0][1] = 6
    reject("minor partition", check_minor, graphs["Petersen"], parts)
    reject("incomplete 5-flow", check_all_five, graphs["Petersen"], vectors[:-1] + vectors[:1])
    damaged = deepcopy(vectors)
    damaged[0][0] = 0
    reject("invalid nonzero", check_all_five, graphs["Petersen"], damaged)
    reject("missing sign", witness, "C3", "chi", 3, triangle["chi"], 6)
    return killed
