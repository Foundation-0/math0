#!/usr/bin/env python3
"""Independent exact lower and upper bounds for the CSS qLDPC code files.

Only Python's standard library is used. No certificate, search data, logical
witness, or group symmetry is used to prune the proof of either lower bound.
Run with --standalone to ignore the companion C records entirely.
"""

import argparse
import copy
import hashlib
import json
import sys
from pathlib import Path


class Rejected(ValueError):
    """Invalid code, false claim, or inconsistent proof record."""


class Shorter(Rejected):
    """A claimed lower bound is contradicted by an explicit logical."""


def require(condition, message):
    if not condition:
        raise Rejected(message)


def unique_object(pairs):
    out = {}
    for key, value in pairs:
        require(key not in out, f"duplicate key {key!r}")
        out[key] = value
    return out


def read(path):
    def invalid(token):
        raise Rejected(f"illegal JSON number {token}")

    return json.loads(
        path.read_text(encoding="utf-8"),
        object_pairs_hook=unique_object,
        parse_constant=invalid,
    )


def support(indices, n):
    require(type(indices) is list and indices, "empty or invalid support")
    word = 0
    for q in indices:
        require(type(q) is int and 0 <= q < n, "invalid qubit index")
        require(not (word >> q & 1), "repeated qubit index")
        word |= 1 << q
    return word


def positions(word):
    while word:
        bit = word & -word
        yield bit.bit_length() - 1
        word ^= bit


def echelon(rows):
    pivots = {}
    for word in rows:
        while word:
            col = word.bit_length() - 1
            if col not in pivots:
                pivots[col] = word
                break
            word ^= pivots[col]
    return pivots


def spans(pivots, word):
    while word:
        row = pivots.get(word.bit_length() - 1)
        if row is None:
            return False
        word ^= row
    return True


def commutes(word, checks):
    return all((word & check).bit_count() % 2 == 0 for check in checks)


def verify_witness(side, indices, d, n, checks, pivots):
    word = support(indices, n)
    require(word.bit_count() == d, f"{side} witness weight")
    require(commutes(word, checks), f"{side} witness syndrome")
    require(not spans(pivots, word), f"{side} witness is a stabilizer")


def prove(n, checks, pivots, d):
    """Rule out all non-stabilizer kernel words of weights 1 through d-1.

    Suppose a shortest counterexample exists. Seed its largest bit. For any
    nonempty proper subset, at least one check is odd. Otherwise the subset
    is itself logical, or deleting it as a stabilizer shortens the logical.
    Each odd row must therefore be touched by some unused bit of the target.
    Split by the largest such bit in one odd row, excluding earlier siblings.
    Pairwise disjoint residual odd rows each cost at least one remaining bit.

    At a fixed small radius, tabulate ALL tails, including the empty tail.
    Two tails of equal syndrome differ by a kernel word of weight <= 2*radius
    <= d-1. Test every collision modulo stabilizers. Consequently one entry
    per syndrome suffices. Overlap between a prefix and a stored tail is safe
    because XOR can only decrease the weight. This also proves completeness
    when fewer bits than the budget are needed.
    """
    limit = d - 1
    radius = min(3 if d >= 10 else 2, limit // 2)
    columns = [0] * n
    for i, row in enumerate(checks):
        for q in positions(row):
            columns[q] |= 1 << i
    degree = max(c.bit_count() for c in columns)
    tails = {0: 0}

    def check_kernel(word):
        if not spans(pivots, word):
            raise Shorter(
                f"logical of weight {word.bit_count()} < {d} on {list(positions(word))}"
            )

    def enter(syndrome, word):
        previous = tails.setdefault(syndrome, word)
        if previous != word:
            check_kernel(previous ^ word)

    bits = [1 << i for i in range(n)]
    if radius:
        for i, c in enumerate(columns):
            enter(c, bits[i])
            if radius >= 2:
                for j in range(i):
                    pair = bits[i] | bits[j]
                    two = c ^ columns[j]
                    enter(two, pair)
                    if radius == 3:
                        for h in range(j):
                            enter(two ^ columns[h], pair | bits[h])

    nodes = [0] * d

    def visit(syndrome, prefix, available, left):
        nodes[left] += 1
        if not syndrome:
            check_kernel(prefix)
            return
        if syndrome.bit_count() > degree * left:
            return
        if left == radius:
            tail = tails.get(syndrome)
            if tail is not None:
                check_kernel(prefix ^ tail)
            return

        odd = syndrome
        occupied = 0
        spare = left
        fewest = n + 1
        choices = 0
        while odd:
            i = odd.bit_length() - 1
            odd ^= 1 << i
            remaining = checks[i] & available
            if not remaining:
                return
            if not (occupied & remaining):
                spare -= 1
                if spare < 0:
                    return
                occupied |= remaining
            count = remaining.bit_count()
            if count < fewest:
                choices, fewest = remaining, count

        while choices:
            q = choices.bit_length() - 1
            bit = bits[q]
            choices ^= bit
            available ^= bit
            visit(syndrome ^ columns[q], prefix | bit, available, left - 1)

    if limit:
        for q in range(n - 1, -1, -1):
            visit(columns[q], bits[q], bits[q] - 1, limit - 1)
    return {
        "excluded_through": limit,
        "nodes_by_budget": nodes,
        "tail_radius": radius,
        "tail_syndromes": len(tails),
    }


def inspect(doc, record=None):
    require(doc["code_type"] == "CSS", "expected CSS")
    n, k = doc["n"], doc["k"]
    require(type(n) is int and 1 <= n <= 1000, "invalid n")
    require(type(k) is int and 1 <= k <= n, "invalid k")
    checks, distance = doc["checks"], doc["distance"]
    require(set(checks) == {"X", "Z"}, "invalid check keys")
    require(set(distance) == {"X", "Z", "d"}, "invalid distance keys")
    rows, bases, weights = {}, {}, {}
    incidence = [0] * n
    for side in "XZ":
        require(type(checks[side]) is list and checks[side], f"invalid {side} checks")
        rows[side] = [support(r, n) for r in checks[side]]
        for indices in checks[side]:
            for q in indices:
                incidence[q] += 1
        bases[side] = echelon(rows[side])
        weights[side] = distance[side]["value"]
        require(
            type(weights[side]) is int and 1 <= weights[side] <= n, f"invalid d{side}"
        )
    require(all(commutes(x, rows["Z"]) for x in rows["X"]), "noncommuting checks")
    rx, rz = len(bases["X"]), len(bases["Z"])
    require(k == n - rx - rz, "wrong dimension")
    d = distance["d"]
    require(type(d) is int and d == min(weights.values()), "wrong minimum distance")
    for side, other in (("X", "Z"), ("Z", "X")):
        verify_witness(
            side, distance[side]["witness"], weights[side], n, rows[other], bases[side]
        )

    canonical = json.dumps(checks, sort_keys=True, separators=(",", ":")).encode()
    result = {
        "n": n,
        "k": k,
        "d": d,
        "dx": weights["X"],
        "dz": weights["Z"],
        "rank_x": rx,
        "rank_z": rz,
        "q": max(incidence),
        "w": max(r.bit_count() for side in rows.values() for r in side),
        "checks_sha256": hashlib.sha256(canonical).hexdigest(),
    }
    if record is not None:
        for key, value in result.items():
            require(
                type(record[key]) is type(value) and record[key] == value,
                f"certificate mismatch {key}",
            )
        for side, other in (("X", "Z"), ("Z", "X")):
            verify_witness(
                side, record["L" + side], weights[side], n, rows[other], bases[side]
            )
    return result, rows, bases


def verify(doc, record=None):
    result, rows, bases = inspect(doc, record)
    for side, other in (("X", "Z"), ("Z", "X")):
        result["proof_" + side] = prove(
            doc["n"], rows[other], bases[side], doc["distance"][side]["value"]
        )
    return result


def mutation_tests(doc, record):
    """Break independent checks, then attack the lower bounds themselves."""
    rejected = []

    def expect(label, reason, mutated, companion=None):
        try:
            inspect(mutated, companion)
        except Rejected as error:
            require(
                reason in str(error), f"{label} failed for unexpected reason {error}"
            )
            rejected.append(label)
            return
        raise Rejected(f"accepted mutation {label}")

    # Pick a column touched by a Z row. Flipping it in an X row changes
    # that inner product, regardless of the other columns.
    bad = copy.deepcopy(doc)
    touched = {q for row in bad["checks"]["Z"] for q in row}
    xrow = max(bad["checks"]["X"], key=len)
    q = min(touched)
    if q in xrow:
        xrow.remove(q)
    else:
        xrow.append(q)
    expect("X_bit_flip", "noncommuting", bad)

    bad = copy.deepcopy(doc)
    bad["checks"]["Z"].append([bad["checks"]["X"][0][0]])
    expect("extra_Z_check", "noncommuting", bad)

    bad = copy.deepcopy(doc)
    bad["k"] += 1
    expect("inflated_k", "wrong dimension", bad)

    bad = copy.deepcopy(doc)
    bad["distance"]["d"] += 1
    expect("inflated_d", "wrong minimum", bad)

    bad = copy.deepcopy(doc)
    bad["checks"]["Z"][0].append(bad["n"])
    expect("bad_index", "invalid qubit", bad)

    bad = copy.deepcopy(doc)
    bad["checks"]["X"][0][0] = False
    expect("boolean_index", "invalid qubit", bad)

    bad = copy.deepcopy(doc)
    bad["checks"]["X"][0].append(bad["checks"]["X"][0][0])
    expect("duplicate_index", "repeated qubit", bad)

    if record is not None:
        for key in ("q", "w", "rank_x", "rank_z", "checks_sha256"):
            bad = dict(record)
            bad[key] = "stale" if key == "checks_sha256" else bad[key] + 1
            expect("false_" + key, "certificate mismatch", doc, bad)

    for side, other in (("X", "Z"), ("Z", "X")):
        bad = copy.deepcopy(doc)
        distance = bad["distance"]
        witness = bad["checks"][side][0]
        distance[side]["witness"] = witness
        distance[side]["value"] = len(witness)
        distance["d"] = min(len(witness), distance[other]["value"])
        expect("stabilizer_" + side, "witness is a stabilizer", bad)

        # Bypass the metadata and witness checks entirely. Relabeling the
        # actual witness to the final columns makes a refutation cheap even
        # at large d. The lower-bound routine still receives matrices only.
        n = doc["n"]
        witness = doc["distance"][side]["witness"]
        order = sorted(set(range(n)).difference(witness)) + sorted(witness)
        index = {old: new for new, old in enumerate(order)}
        permuted = {
            s: [support([index[q] for q in row], n) for row in doc["checks"][s]]
            for s in "XZ"
        }
        try:
            prove(n, permuted[other], echelon(permuted[side]), len(witness) + 1)
        except Shorter:
            rejected.append("false_lower_bound_" + side)
        else:
            raise Rejected(f"accepted false d{side}+1 lower bound")
    return rejected


def discover():
    root = Path(__file__).resolve().parent / "candidates"
    paths = []
    for directory in sorted(root.iterdir()):
        if directory.is_dir():
            path = directory / "codes" / (directory.name + ".json")
            require(
                list((directory / "codes").glob("*.json")) == [path],
                f"expected one code at {path}",
            )
            paths.append(path)
    require(paths, "no candidates")
    return paths


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("codes", type=Path, nargs="*", help="official CSS JSON paths")
    parser.add_argument(
        "--standalone", action="store_true", help="ignore companion exact.json"
    )
    parser.add_argument(
        "--mutations", action="store_true", help="also require adversarial rejection"
    )
    args = parser.parse_args()
    try:
        for path in args.codes or discover():
            doc = read(path)
            record = (
                None if args.standalone else read(path.parent.parent / "exact.json")
            )
            if not args.standalone:
                require(type(record) is dict, "expected certificate object")
            result = verify(doc, record)
            result["code"] = path.name
            result["certificate_checked"] = record is not None
            if args.mutations:
                result["rejected"] = mutation_tests(doc, record)
            print(json.dumps(result, sort_keys=True, separators=(",", ":")), flush=True)
    except (OSError, ValueError, TypeError, KeyError, IndexError) as error:
        print(f"REJECTED {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
