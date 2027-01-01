"""Build the shared certificate stream, replay it in Python and emit canonical JSON."""

import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import product
import json
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import arithmetic
import crossover
import ledger
from towers import Tower, cmp_tower, hierarchy, sign, verify as verify_towers


NODES = ("bound3", "bound4", "bound6", "entire", "regular", "no_strip_pole", "no_strip_zero")
MASK = 2**128 - 1


def truth_sets():
    """Complete Boolean valuations of the three projected analytic requirements."""
    cases = list(product((False, True), repeat=3))
    masks = [sum(1 << i for i, (p, z, e) in enumerate(cases) if test(p, z, e))
             for test in (lambda p, z, e: p and e, lambda p, z, e: p and z,
                          lambda p, z, e: p, lambda p, z, e: z)]
    # Possible positions of an abstract ratio relative to three increasing bounds.
    # Keep the two domains disjoint.
    return [1, 3, 7] + [m << 4 for m in masks]


def diagram():
    sets = truth_sets()
    strict = [sum(1 << j for j, b in enumerate(sets) if a != b and a & b == a)
              for a in sets]
    covers = list(strict)
    for i, successors in enumerate(strict):
        for j, further in enumerate(strict):
            if successors & (1 << j):
                covers[i] &= ~further
    return tuple(covers), strict


def valid_diagram(edges):
    covers, strict = diagram()
    if len(edges) != len(covers) or any(x >= 1 << len(edges) for x in edges):
        return False
    reach = list(edges)
    for k in range(len(edges)):
        for i in range(len(edges)):
            if reach[i] & (1 << k):
                reach[i] |= reach[k]
    return (all(not (row & (1 << i)) for i, row in enumerate(reach))
            and reach == strict and edges == covers)


def split(x):
    return x & MASK, x >> 128


def curve(a, b):
    r, k, f, raw, minimal, n = arithmetic.frey(a, b)
    return (a, b, r, k, f, n, 6, *split(raw), *split(minimal), *split(n**6),
            1 + sign(minimal, n**6))


@lru_cache(maxsize=1)
def statements():
    return [(i, code, int(row["lines"]), 1) for i, (code, row) in
            enumerate(zip(ledger.codes(), ledger.table("ledger.tsv"), strict=True))]


@lru_cache(maxsize=512)
def radical(a, b):
    return arithmetic.radical(a, b)


def accept(kind, v):
    """Independent arithmetic verifier for the bounded interchange format."""
    if any(type(x) is not int or not 0 <= x <= MASK for x in v):
        return False
    if kind == "T" and len(v) == 9:
        if MASK in (v[2], v[6]):
            return False
        try:
            return v[8] == 1 + cmp_tower(Tower(*v[:4]), Tower(*v[4:8]))
        except ValueError:
            return False
    if kind == "H" and len(v) == 14:
        n, source = v[:2]
        if not 1 <= n < 2**64 or source > 1:
            return False
        a, b, c = hierarchy(n, source)
        return (v[2:] == a.fields() + b.fields() + c.fields()
                and cmp_tower(a, b) == cmp_tower(b, c) == -1)
    if kind == "O":
        a, b, c = hierarchy(1, 0)
        return v == (0, 1, 0, 1 + cmp_tower(a, b), 1 + cmp_tower(b, c))
    if kind == "S":
        return v in statements()
    if kind == "D":
        return valid_diagram(v)
    if kind in ("F", "Q") and len(v) >= 3:
        a, b, r = v[:3]
        if min(a, b) < 1 or a+b >= 2**33 or gcd(a, b) != 1 or radical(a, b) != r:
            return False
        if kind == "F":
            return v == curve(a, b)
        if len(v) == 6:
            p, q, result = v[3:]
            if not 1 <= p <= 10 or not 1 <= q <= 16:
                return False
            g = gcd(p, q)
            return (r**(q//g) < 2**1024 and
                    result == 1 + sign((a+b)**p, r**q))
    if kind == "R" and len(v) == 2:
        which, q = v
        if not 1 <= q <= 2**36:
            return False
        if which == 0:
            return (q-1)**27 <= 2**800 < q**27
        if which == 1:
            return (q-1)**4 * 11**25 <= 500**25 < q**4 * 11**25
    return False


def change(v, index, value):
    return v[:index] + (value,) + v[index+1:]


def records():
    """Each group pairs a valid witness with its distinct invalid variants."""
    for n in (1, 2, 3, 6, 17, 97, 2**32, 2**64-1):
        for s in (0, 1):
            a, b, c = hierarchy(n, s)
            v = (n, s, *a.fields(), *b.fields(), *c.fields())
            yield "H", v, [change(v, 7, 3), change(v, 9, 1), change(v, 1, 1-s),
                           change(v, 12, v[12]+1)]
    pool = [Tower(b, h, t, m)
            for b, h, t, m in product((2, 3), range(2, 7),
                                       (0, 1, 2, 3, 4, 6, 8, 64, 102, 127, 128, MASK-1),
                                       (1, 3)) if h != 2 or m == 1]
    for a, b in product(pool, repeat=2):
        v = a.fields() + b.fields() + (1 + cmp_tower(a, b),)
        yield "T", v, []
    for a, b in ((2, 3), (3, 4), (4, 5), (5, 6)):
        v = (2, a, 102, 1, 2, b, 102, 1, 0)
        yield "T", v, [change(v, 8, 1), change(v, 8, 2), change(v, 1, 7)]
    v = (0, 1, 0, 0, 0)
    yield "O", v, [change(v, i, 1-v[i]) for i in range(5)] + [(0, 1, 0, 1, 1)]
    for v in statements():
        yield "S", v, [change(v, 1, (v[1]+1) % 5), change(v, 3, 0)]
    edges, _ = diagram()
    yield "D", edges, [change(edges, i, edges[i] ^ (1 << j))
                       for i, j in product(range(7), repeat=2)]
    for name, a, b, c, r in arithmetic.observations():
        for cut in arithmetic.CUTS:
            p, q = cut.denominator, cut.numerator
            v = (a, b, r, p, q, 1 + sign(c**p, r**q))
            bad = [change(v, 5, (v[5]+1) % 3), change(v, 2, r//2)] if name else []
            yield "Q", v, bad
    v = (2, 6436341, 15042, 10, 16, 2)
    yield "Q", v, [change(v, 2, v[2]//p) for p in (2, 3, 23, 109)]
    yield "Q", (1, 1, 2, 1, 1, 1), [(1, 1, 2, 1, 1, 2), (1, 1, 2, 0, 0, 1)]
    pairs = [(a, b) for _, a, b, _ in arithmetic.HITS]
    for a, b in pairs + [(1, 3), (3, 1), (1, 7), (7, 1), (3, 16), (3, 32)]:
        v = curve(a, b)
        yield "F", v, [change(v, i, v[i] ^ 1) for i in range(2, len(v))]
    for i, q in enumerate((830629362, 22901200281)):
        yield "R", (i, q), [(i, q-1), (i, q+1)]


def benchmark():
    """Equal blocks, six record types, full checks on small arithmetic inputs."""
    for j in range(256):
        n = (1 << (j % 60)) + j
        a, b, c = hierarchy(n, j % 2)
        yield "H", (n, j % 2, *a.fields(), *b.fields(), *c.fields())
        x, y = ((b, c), (b, a), (c, c), (a, c))[j % 4]
        yield "T", (*x.fields(), *y.fields(), 1 + cmp_tower(x, y))
        yield "S", statements()[j % 41]
        yield "D", diagram()[0]
        u, w = ((1, 3), (1, 7), (3, 1), (3, 16), (3, 32), (1, 8))[j % 6]
        r = radical(u, w)
        yield "Q", (u, w, r, 2, 3, 1 + sign((u+w)**2, r**3))
        yield "F", curve(u, w)


def line(kind, v):
    return (kind + " " + " ".join(map(str, v)) + "\n").encode()


def replay(out):
    good, bad = Counter(), Counter()
    invalid = set()
    inputs, verdicts = bytearray(), bytearray()
    for kind, v, mutations in records():
        for expected, entries in ((1, [v]), (0, mutations)):
            for claim in entries:
                actual = int(accept(kind, claim))
                if actual != expected:
                    raise ArithmeticError((kind, claim, expected))
                wire = line(kind, claim)
                if expected:
                    good[kind] += 1
                elif wire not in invalid:
                    invalid.add(wire)
                    bad[kind] += 1
                else:
                    continue
                inputs.extend(wire)
                verdicts.extend(f'["{kind}",{actual}]\n'.encode())
    if len(invalid) < 65:
        raise ValueError("too few negative controls")
    if out is not None:
        out.mkdir(exist_ok=True, parents=True)
        (out / "records.txt").write_bytes(inputs)
        (out / "expected.jsonl").write_bytes(verdicts)
        (out / "bench.txt").write_bytes(b"".join(line(*row) for row in benchmark()))
    return {"accepted": dict(good), "rejected": dict(bad), "unique_mutants": len(invalid),
            "inputs_sha256": sha256(inputs).hexdigest(),
            "verdicts_sha256": sha256(verdicts).hexdigest()}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--export", type=Path, help="write C inputs and expected JSON lines")
    args = cli.parse_args()
    result = dict(towers=verify_towers(), ledger=ledger.verify(), arithmetic=arithmetic.verify(),
                  crossover=crossover.verify(), verification=replay(args.export),
                  order=dict(nodes=NODES, models=truth_sets(), covers=diagram()[0],
                             closure=diagram()[1]))
    print(json.dumps(result, sort_keys=True, separators=(",", ":"), allow_nan=False))


if __name__ == "__main__":
    main()
