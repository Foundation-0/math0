"""Independently certify LYM weights, binary32 drift and non-order witnesses."""

import json
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial, lcm
from pathlib import Path


DATA = Path(__file__).resolve().parent / "data"


class Rejected(ValueError):
    pass


def require(ok, reason):
    if not ok:
        raise Rejected(reason)


def rows(file):
    with (DATA / file).open(encoding="ascii") as stream:
        for number, line in enumerate(stream, 1):
            row = json.loads(line)
            canonical = json.dumps(row, sort_keys=True, separators=(",", ":"))
            require(type(row) is dict and line == canonical + "\n",
                    f"{file} line {number} is not canonical JSON")
            yield row


def equal(row, **fields):
    # Keep 1, true and 1.0 distinct, even in nested lists.
    require(json.dumps(row, sort_keys=True) == json.dumps(fields, sort_keys=True),
            f"incorrect certificate {row}, expected {fields}")


class Boolean:
    def __init__(self, n):
        self.n = n
        self.vertices = range(1 << n)
        self.scale = lcm(*(comb(n, k) for k in range(n + 1)))
        self.bound = comb(n, n // 2)
        self.layers = {
            sum(1 << s for s in self.vertices if s.bit_count() == k)
            for k in range(n + 1)
        }
        # Bit j marks the saturated chain of prefixes of permutation j.
        self.incidence = [0] * (1 << n)
        for j, perm in enumerate(permutations(range(n))):
            subset = 0
            self.incidence[0] |= 1 << j
            for element in perm:
                subset |= 1 << element
                self.incidence[subset] |= 1 << j
        for s, paths in enumerate(self.incidence):
            k = s.bit_count()
            require(paths.bit_count() == factorial(k) * factorial(n - k),
                    "incorrect number of maximal chains through a point")

    def verify(self, row):
        n = self.n
        mask = row.get("mask")
        require(type(mask) is int and 0 <= mask < 1 << (1 << n), "family out of range")
        members = [s for s in self.vertices if mask >> s & 1]
        # For x < y as integers, only x can be a proper subset of y.
        anti = all(x & ~y for x, y in combinations(members, 2))
        mass = Fraction()
        covered = 0
        for s in members:
            paths = self.incidence[s]
            if anti:
                require(not (covered & paths), "antichain repeats a maximal chain")
            covered |= paths
            mass += Fraction(1, comb(n, s.bit_count()))
        # Comparable sets lie on a common maximal chain and conversely.
        maximal = anti and all(paths & covered for paths in self.incidence)
        require(self.scale % mass.denominator == 0, "nonintegral scale")
        equal(row, n=n, mask=mask, antichain=anti, maximal=maximal,
              fraction=[mass.numerator, mass.denominator], le=mass <= 1,
              scaled=mass.numerator * (self.scale // mass.denominator))
        if anti:
            require(mass == Fraction(covered.bit_count(), factorial(n)), "chain measure")
            require(Fraction(len(members), self.bound) <= mass <= 1, "LYM bound")
            require(len(members) <= self.bound, "Sperner bound")
            require((mass == 1) == (mask in self.layers), "LYM equality")
            require((len(members) == self.bound) ==
                    (mask in self.layers and members[0].bit_count() in {n // 2, (n + 1) // 2}),
                    "Sperner equality")
        return members


def verify_families():
    cubes = {n: Boolean(n) for n in range(2, 7)}
    accepted = {n: set() for n in cubes}
    controls = {n: set() for n in cubes}
    mixed = maximal = 0
    asymmetric_pairs = set()
    asymmetric_mixed = set()
    maximal_pairs = set()
    for row in rows("families.jsonl"):
        n = row.get("n")
        require(type(n) is int and n in cubes, "unsupported dimension")
        members = cubes[n].verify(row)
        anti = row["antichain"]
        varied = len({s.bit_count() for s in members}) > 1
        bucket = (accepted if anti else controls)[n]
        mask = row["mask"]
        require(mask not in bucket, "duplicate family")
        bucket.add(mask)
        mixed += anti and varied
        maximal += row["maximal"]
        if n == 6 and row["maximal"]:
            maximal_pairs.update(combinations(members, 2))
        if anti and (len(members) == 2 or (varied and row["maximal"])):
            frequencies = {sum(s >> i & 1 for s in members) for i in range(n)}
            if len(frequencies) > 1:
                if len(members) == 2:
                    asymmetric_pairs.add(n)
                if varied and row["maximal"]:
                    asymmetric_mixed.add(n)
    # A mixed antichain in B3 is a singleton and its complement. Each
    # coordinate occurs once, so unequal frequencies first occur in B4.
    require(asymmetric_pairs == {3, 4, 5, 6}, "missing asymmetric pair")
    require(asymmetric_mixed == {4, 5, 6}, "missing asymmetric maximal mixed family")

    # Up-sets correspond uniquely to their minimal antichains. Split each
    # truth table at its last coordinate, with the lower slice in the upper.
    upsets = [0, 1]
    for n in range(1, 6):
        upsets = [lo | (hi << (1 << (n - 1))) for lo in upsets for hi in upsets
                  if lo & ~hi == 0]
        if n >= 2:
            require(len(accepted[n]) == len(upsets), f"incomplete B{n}")

    for n, cube in cubes.items():
        require(cube.layers <= accepted[n], f"missing B{n} layers")
        require(controls[n] == {3, 10, (1 << (1 << n)) - 1}, "missing controls")
    # Rebuild greedy completions via path intersection, without comparability masks.
    cube = cubes[6]
    sample = cube.layers | {0} | {1 << x for x in cube.vertices}
    incomparable = set()
    for x, y in combinations(cube.vertices, 2):
        if cube.incidence[x] & cube.incidence[y]:
            continue
        incomparable.add((x, y))
        family = (1 << x) | (1 << y)
        sample.add(family)
        paths = cube.incidence[x] | cube.incidence[y]
        for s, visits in enumerate(cube.incidence):
            if not visits & paths:
                paths |= visits
                family |= 1 << s
        sample.add(family)
    require(sample == accepted[6], "incomplete B6 sample")
    require(maximal_pairs == incomparable, "missing maximal extension")
    count = sum(map(len, accepted.values()))
    print(f"LYM and Sperner antichains={count} maximal={maximal} mixed={mixed} "
          f"controls={sum(map(len, controls.values()))} layers=25 middle=7 "
          f"B6_pairs={len(maximal_pairs)}")
    return cubes


def nearest_even(numerator, denominator):
    q, r = divmod(numerator, denominator)
    return q + int(2 * r > denominator or (2 * r == denominator and q % 2 == 1))


def repeated_sum(denominator, count):
    """Emulate binary32 by counting units in the last place of the rounded term."""
    unit_power = 23 + (denominator - 1).bit_length()
    term = nearest_even(1 << unit_power, denominator)
    total = 0
    for _ in range(count):
        exact = total + term
        step = 1 << max(0, exact.bit_length() - 24)
        total = nearest_even(exact, step) * step

    def bits(value):
        shift = value.bit_length() - 24
        exponent = 127 + 23 + shift - unit_power
        require(0 < exponent < 255 and value % (1 << shift) == 0, "non-normal value")
        fraction = (value >> shift) - (1 << 23)
        return f"{(exponent << 23) | fraction:08x}"

    return bits(term), bits(total)


def verify_drift(row, n, rank):
    size = comb(n, rank)
    extra = None
    if n == 17:
        # A full 8th layer followed by {1,...,9}. The last summand is
        # identical by binomial symmetry and breaks the antichain property.
        extra = (1 << (rank + 1)) - 1
        require(comb(n, extra.bit_count()) == size, "unequal extra weight")
    count = size + int(extra is not None)
    exact = Fraction(count, size)
    term, total = repeated_sum(size, count)
    equal(row, n=n, rank=rank, extra=extra, term_bits=term, sum_bits=total,
          fraction=[exact.numerator, exact.denominator])
    rounded = int(total, 16)
    require((exact == 1 and rounded > 0x3f800000) or
            (exact > 1 and rounded < 0x3f800000), "no boundary crossing")


def block_bounds(vertices, relation, comparable, witness, partition):
    def allowed(group):
        return all(((x, y) in relation or (y, x) in relation) == comparable
                   for x, y in combinations(group, 2))

    require(type(witness) is list and type(partition) is list, "missing witnesses")
    for block in [witness, *partition]:
        require(type(block) is list and block and all(type(x) is int and x in vertices
                                                     for x in block), "invalid block")
        require(len(set(block)) == len(block) and allowed(block), "invalid pair")
    require(sorted(x for block in partition for x in block) == list(vertices),
            "partition mismatch")
    # A larger witness contains one of size exactly one more. Any partition
    # with fewer blocks is a colouring with at most one fewer colours.
    require(not any(allowed(b) for b in combinations(vertices, len(witness) + 1)),
            "nonmaximum witness")
    colours = range(len(partition) - 1)
    for labelling in product(colours, repeat=len(vertices)):
        require(any(not allowed([v for v in vertices if labelling[v] == c])
                    for c in colours), "nonminimum partition")


def verify_invalid(row, name):
    n = 2 if name == "two-cycle" else 5
    vertices = range(n)
    edges = {(i, j) for i in vertices for j in vertices if (j - i) % n <= 1}
    if name == "doubled-edge":
        edges.add((1, 0))
    anti = next(([x, y] for x, y in permutations(vertices, 2)
                 if (x, y) in edges and (y, x) in edges), None)
    trans = next(([x, y, z] for x, y, z in product(vertices, repeat=3)
                  if (x, y) in edges and (y, z) in edges and (x, z) not in edges), None)
    require(anti or trans, "expected a failed axiom")
    chain, antichain = row.get("chain"), row.get("antichain")
    chains, levels = row.get("chains"), row.get("levels")
    equal(row, name=name, up=[sum(1 << y for x, y in edges if x == v) for v in vertices],
          antisymmetry=anti, transitivity=trans, chain=chain, antichain=antichain,
          chains=chains, levels=levels)
    block_bounds(vertices, edges, True, chain, chains)
    block_bounds(vertices, edges, False, antichain, levels)
    width, height = len(antichain), len(chain)
    gaps = (len(chains) - width, len(levels) - height, n - width * height)
    require(gaps == ((0, 0, 0) if n == 2 else (1, 1, 1)), "incorrect gaps")


def verify_examples():
    drift = list(rows("drift.jsonl"))
    invalid = list(rows("invalid.jsonl"))
    for row, (n, rank) in zip(drift, [(5, 2), (5, 3), (6, 3), (17, 8)], strict=True):
        verify_drift(row, n, rank)
    for row, name in zip(invalid, ["two-cycle", "five-cycle", "doubled-edge"], strict=True):
        verify_invalid(row, name)
    print("Binary32 crossings=4, invalid relations=3, duality and product failures=2")
    return drift, invalid


def mutations(cubes, drift, invalid):
    middle = next(r for r in rows("families.jsonl")
                  if r["n"] == 4 and r["mask"].bit_count() == 6)
    control = next(r for r in rows("families.jsonl") if r["n"] == 3 and r["mask"] == 10)
    tests = [
        (cubes[4].verify, middle, dict(mask=1 << 16, fraction=[2, 2], scaled=11,
                                      le=False, antichain=False, maximal=False, n=4.0)),
        (cubes[3].verify, control, dict(antichain=True, le=False)),
        (lambda r: verify_drift(r, 5, 2), drift[0],
         dict(sum_bits="3f800000", term_bits="3dcccccc", fraction=[9, 10])),
        (lambda r: verify_drift(r, 17, 8), drift[3], dict(extra=255, rank=9)),
        (lambda r: verify_invalid(r, "two-cycle"), invalid[0], dict(antisymmetry=None)),
        (lambda r: verify_invalid(r, "five-cycle"), invalid[1],
         dict(up=[7, 6, 12, 24, 17], transitivity=[2, 3, 0], chain=[0], antichain=[0, 1],
              levels=[[0, 2], [1, 3], [3]], chains=[[i] for i in range(5)]))
    ]
    killed = 0
    for check, original, changes in tests:
        check(original)
        for key, bad in changes.items():
            try:
                check({**original, key: bad})
            except Rejected:
                killed += 1
            else:
                raise RuntimeError(f"accepted corrupted {key}")
    print(f"Family, rounding and relation mutations rejected={killed}")


if __name__ == "__main__":
    mutations(verify_families(), *verify_examples())
