"""Inject invalid data directly into the checker, bypassing the file hashes."""

from copy import deepcopy
from functools import partial
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from verify import (Invalid, check_form, check_hermite, check_projective_plane,
                    check_system, read_records, unique_object)


def reject(check, record):
    try:
        check(record)
    except Invalid:
        return 1
    raise RuntimeError("accepted corrupted certificate", record)


def leaves(obj, path=()):
    if type(obj) is dict:
        for k, v in obj.items():
            yield from leaves(v, path + (k,))
    elif type(obj) is list:
        for k, v in enumerate(obj):
            yield from leaves(v, path + (k,))
    elif type(obj) is int:
        yield path, obj


def replace(obj, path, value):
    result = deepcopy(obj)
    node = result
    for k in path[:-1]:
        node = node[k]
    node[path[-1]] = value
    return result


def corrupt_forms(forms):
    count = 0
    f = forms["mixed-torsion"]
    check_form(f)
    # Every entry, including all eight change-of-basis matrices and inverses.
    for path, x in leaves(f):
        count += reject(check_form, replace(f, path, x + 1))
        count += reject(check_form, replace(f, path, float(x)))
    for path, bad in [(("A", 0), []), (("smith", "d"), [2, 6, 24, 0]),
                      (("row", "Wi"), None), (("column", "H"), []),
                      (("quotient", "free"), False), (("delta",), [])]:
        count += reject(check_form, replace(f, path, bad))
    for key in f:
        count += reject(check_form, {k: v for k, v in f.items() if k != key})
    # Keep UAV = S and the claimed prefix products, break only canonicity.
    I = [[1, 0], [0, 1]]
    for a, b in ((2, 3), (-1, 4), (0, 2)):
        g = deepcopy(forms["two-obstructions"])
        g["A"] = [[a, 0], [0, b]]
        g["smith"] = dict(U=I, Ui=I, V=I, Vi=I, S=g["A"], d=[a, b])
        g["delta"] = [a, a*b]
        count += reject(check_form, g)
    for row in (False, True):
        for W, Wi in [([[1, 0], [1, 1]], [[1, 0], [-1, 1]]),
                      ([[1, 0], [-1, 1]], [[1, 0], [1, 1]]),
                      ([[0, 1], [1, 0]], [[0, 1], [1, 0]]),
                      ([[-1, 0], [0, 1]], [[-1, 0], [0, 1]])]:
            # Lattice and inverse equations still hold for the wrong H.
            if row:
                W, Wi = ([[u, v] for u, v in zip(*X)] for X in (W, Wi))
            count += reject(partial(check_hermite, I, rank=2, maximal=1, row=row),
                            dict(W=W, Wi=Wi, H=W))
    count += reject(check_projective_plane, replace(forms["rp2"], ("A", 0, 0), -1))
    count += reject(partial(json.loads, object_pairs_hook=unique_object), '{"x":1,"x":0}')
    return count


def corrupt_systems(forms):
    count = 0
    for record in read_records(ROOT / "data/systems.jsonl"):
        f = forms[record["name"]]
        check = partial(check_system, f)
        check(record)
        ans = record["answer"]
        count += reject(check, replace(record, ("answer", "kind"), "invalid"))
        count += reject(check, replace(record, ("b", 0), False))
        if ans["kind"] == "integer":
            # Changing b invalidates x even if the new b is feasible.
            count += reject(check, replace(record, ("b", 0), record["b"][0] + 1))
            for j, col in enumerate(zip(*f["A"])):
                if any(col):
                    count += reject(check, replace(record, ("answer", "x", j), ans["x"][j] + 1))
        elif ans["kind"] == "inconsistent":
            count += reject(check, replace(record, ("answer", "left"), [0] * len(record["b"])))
            if any(f["A"][0]):
                count += reject(check, replace(record, ("answer", "left", 0), ans["left"][0] + 1))
        else:
            for den in (0, 1, -ans["den"], float(ans["den"])):
                count += reject(check, replace(record, ("answer", "den"), den))
            count += reject(check, replace(record, ("answer", "num"), [0] * len(record["b"])))
            for j, col in enumerate(zip(*f["A"])):
                if any(col):
                    a, d = ans["q"][j]
                    for bad in ([a + d, d], [2 * a, 2 * d], [a, 0], [a, -d]):
                        count += reject(check, replace(record, ("answer", "q", j), bad))
            if record["name"] == "parity" and record["b"] == [1]:
                # y^T b stays nonintegral, but y^T A becomes nonintegral too.
                count += reject(check, replace(record, ("answer", "den"), 3))
    return count


if __name__ == "__main__":
    fixtures = {f["name"]: f for f in read_records(ROOT / "data/forms.jsonl")}
    forms_count = corrupt_forms(fixtures)
    systems_count = corrupt_systems(fixtures)
    print(f"Python mutations rejected={forms_count + systems_count} "
          f"forms={forms_count} systems={systems_count}")
