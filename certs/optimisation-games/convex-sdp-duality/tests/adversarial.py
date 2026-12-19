"""Deterministic proof mutations, wire corruption and C frame mutations."""

import sys
from copy import deepcopy
from fractions import Fraction
from pathlib import Path

if __name__ == "__main__" and not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from src import crosscheck, records
from src.exact import check


def targets(r):
    """Choose eight independent mathematical changes in each certificate."""
    if r["kind"] == "graph":
        return [
            ("value",), ("x", 0, 0), ("x", 0, 1), ("x_ldl", "d", 0),
            ("s_ldl", "d", 0), ("s_ldl", "L", 0, 0),
            ("y", 0) if "cut" in r else ("y",),
            ("max_cut",) if "cut" in r else ("chi",),
        ]
    if r["id"] == "motzkin-obstruction":
        return [
            ("planes", 0, 2), ("forced_zero", 0, 1), ("diagonal",), ("basis", 1, 1),
            ("moments", 0), ("pairing",), ("separator", "d", 1), ("separator", "L", 2, 0),
        ]
    if r["kind"] == "sos":
        return [
            ("Q", 0, 0), ("Q", 0, 1), ("d", 0), ("d", -1), ("L", 0, 0),
            ("L", 1, 0), ("polynomial", 0, 1),
            ("multiplier", 0, 1) if "multiplier" in r else ("basis", 0, 0),
        ]
    if r["id"] == "unattained":
        return [
            ("infimum",), ("excluded_minor",), ("path", 0, 0, 0), ("path", 1, 0, 1),
            ("path", 2, 1, 1), ("interior", 1, 1), ("s_ldl", "d", 1), ("y", 0),
        ]
    special = {
        "finite-gap": [("primal_zero_row",), ("dual_zero_row",)],
        "reduced-face": [("exposer", 1), ("support", 0)],
    }
    return [
        ("primal",), ("dual",), ("x", 0, 0), ("x_ldl", "d", 0),
        ("s_ldl", "d", 0), ("y", -1),
        *special.get(r["id"], [("b", 0), ("c", 0, 1)]),
    ]


def changed(record, path, change):
    mutant = deepcopy(record)
    item = mutant
    for index in path[:-1]:
        item = item[index]
    item[path[-1]] = change(item[path[-1]])
    return records.serialize(mutant)


def perturb(value):
    if type(value) is int:
        return value + 1
    if type(value) is list:
        # Perturb the least significant field coordinate while staying in the field.
        return [*value[:-1], perturb(value[-1])]
    return str(Fraction(value) + Fraction(1, 10**30))


def corruptions(r):
    raw = records.serialize(r)
    yield raw[:-2]                      # truncated object
    yield raw + b"{}"                   # trailing object
    yield raw + b"\x00"                # embedded NUL
    yield raw.replace(b'"id"', b'"\xffid"', 1)
    yield b'{"id":"forged",' + raw[1:]
    yield b'{"kind":false,' + raw[1:]
    yield b'{"unexpected":1,' + raw[1:]
    yield b'{"unexpected":NaN,' + raw[1:]
    yield b'{"unexpected":1e500,' + raw[1:]
    yield b'{"unexpected":-Infinity,' + raw[1:]
    for key in ("id", "kind", targets(r)[0][0]):
        obj = r.copy()
        del obj[key]
        yield records.serialize(obj)
    yield records.serialize(dict(r, id=r["id"] + "-unknown"))
    yield records.serialize(dict(r, kind="invalid"))
    # Replace one required scalar with each malformed representation.
    key = (("polynomial", 0, 1) if "polynomial" in r else
           ("s_ldl", "L", 0, 0))
    for invalid in (None, False, True, 1, 1.0, [], {}, "", "1/0", "0/1", "-0",
                    " 1", "1e999999999", "1" * 161, "2/2"):
        yield changed(r, key, lambda _: invalid)


def reject(stream, expected):
    seen = set()
    for raw in stream:
        check(raw not in seen, "duplicate trial")
        seen.add(raw)
        try:
            records.read_one(raw)
        except ValueError:
            continue
        raise RuntimeError(f"accepted invalid record {raw[:180]!r}")
    check(len(seen) == expected, "trial count changed")
    return len(seen)


def native_mutations(corpus):
    """Increment each entry in b, C, X, both pivot vectors and objectives."""
    run = crosscheck.checker()
    total = 0
    for name, pair, optimal in crosscheck.rational_pairs(corpus):
        n, m, scale, words = crosscheck.frame(pair)
        check(run(n, m, scale, words, optimal), "invalid baseline")
        start = m*n*n
        dx = start + 2*m + 3*n*n
        ds = dx + n + n*n
        for i in [*range(start, start+m+2*n*n), *range(dx, dx+n), *range(ds, ds+n+2)]:
            altered = words.copy()
            altered[i] += 1
            check(not run(n, m, scale, altered, optimal), f"C accepted {name} at word {i}")
            total += 1
    return total


def main():
    corpus = records.read_all()
    mutations = reject((changed(r, path, perturb) for r in corpus for path in targets(r)), 192)
    corrupt = reject((raw for r in corpus for raw in corruptions(r)), 720)
    native = native_mutations(corpus)
    check(native == 1448, "native trial count changed")
    print(f"Killed {mutations}/{mutations} mathematical mutations and {native}/{native} "
          f"C frame mutations. Rejected {corrupt}/{corrupt} corrupt records.")


if __name__ == "__main__":
    main()
