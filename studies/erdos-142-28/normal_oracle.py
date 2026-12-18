"""Independent exact cover check of compatible binary normals."""

import json
from functools import cache, reduce
from itertools import combinations, permutations
from operator import xor


def covers(points, anchored=False):
    """Cover each point once and each unordered pair at most once.

    A row chooses the normal at p. It occupies the pairs {p,q} on which
    this normal fails to separate p and q. No two rows can occupy a pair.
    Each column is stored as a bit mask of the rows containing it.
    """
    points = sorted(points)
    columns = {p: 0 for p in points}
    columns.update({frozenset(pair): 0 for pair in combinations(points, 2)})
    rows = []
    labels = []
    for p in points:
        for v in range(1, 16 if anchored else 32):
            if anchored and (p & v).bit_count() % 2 == 0:
                continue
            row = [p]
            for q in points:
                if p != q and ((p ^ q) & v).bit_count() % 2 == 0:
                    row.append(frozenset((p, q)))
            # After translating p to zero in its hyperplane, all the
            # other points there must have anchored restricted normals.
            if not anchored and len(row) > 12:
                continue
            for col in row:
                columns[col] |= 1 << len(rows)
            rows.append(row)
            labels.append((p, v))

    compatible = []
    for row in rows:
        conflicts = 0
        for col in row:
            conflicts |= columns[col]
        compatible.append(~conflicts)

    def search(live, todo):
        if not todo:
            yield []
            return
        count = len(rows) + 1
        for col in todo:
            n = (live & col).bit_count()
            if n == 0:
                return
            if n < count:
                best = col
                count = n
        rest = todo - {best}
        choices = best & live
        while choices:
            i = choices.bit_length() - 1
            for answer in search(live & compatible[i], rest):
                yield [labels[i]] + answer
            choices ^= 1 << i

    primary = frozenset(columns[p] for p in points)
    return search((1 << len(rows)) - 1, primary)


def relation_key(holes, d):
    """Canonicalise the kernel of the matrix of columns (p,1).

    The columns span dimension d+1. Equal kernels after reordering give
    a linear isomorphism of these spans preserving the last coordinate.
    Its restriction to last coordinate one is an affine isomorphism,
    which extends to the ambient space by completing bases. In dimension
    three, seven or eight distinct points have just one type per size.
    """
    if d == 3:
        return ()
    rel = []
    for k in range(4, len(holes) + 1, 2):
        for subset in combinations(range(len(holes)), k):
            if reduce(xor, (holes[i] for i in subset)) == 0:
                rel.append(sum(1 << i for i in subset))
    # All kernel bases occur. Sorting columns removes the point order.
    def signatures():
        for basis in permutations(rel, len(holes) - d - 1):
            span = {0}
            for word in basis:
                span |= {word ^ u for u in span}
            if len(span) == 1 + len(rel):
                yield tuple(sorted(sum(((word >> i) & 1) << j
                                       for j, word in enumerate(basis))
                                   for i in range(len(holes))))

    return min(signatures())


def representatives(count):
    """Normalise an affine frame and vary every remaining point."""
    types = {}
    for d in (3, 4, 5):
        frame = {0} | {2**i for i in range(d)}
        for extra in combinations(sorted(set(range(2**d)) - frame), count - d - 1):
            holes = frame.union(extra)
            types.setdefault((d, relation_key(sorted(holes), d)), holes)
    return types.values()


@cache
def forced(banned):
    """Differences shared by every admissible five-point set.

    A triangle in the forbidden directions limits any fibre to eight,
    one per coset of a two-space. Translate any five points to put zero
    in the set, then extend a clique by increasing labels.
    """
    if not any(x ^ y in banned for x, y in combinations(banned, 2)):
        raise AssertionError("no forbidden triangle")
    choices = sorted(set(range(1, 32)) - banned)
    common = set(choices)
    for a, b in combinations(choices, 2):
        if a ^ b in banned:
            continue
        tail = [x for x in choices if x > b and x ^ a not in banned and x ^ b not in banned]
        for c, d in combinations(tail, 2):
            if c ^ d not in banned:
                common.intersection_update((a, b, c, d, a ^ b, a ^ c, a ^ d,
                                            b ^ c, b ^ d, c ^ d))
    return common


def extension(holes, labels):
    """Find seven holes in which at most one fibre can reach size five."""
    compulsory = {}
    for q in holes:
        banned = frozenset(p ^ q for p, v in labels if ((p ^ q) & v).bit_count() % 2 == 0)
        compulsory[q] = forced(banned)
    for exceptional in holes:
        if all(p ^ q in compulsory[p] and p ^ q in compulsory[q]
               for p, q in combinations(holes - {exceptional}, 2)):
            return
    raise AssertionError("no seven mutually obstructing holes")


def construction():
    normals = (14, 31, 1, 20, 27, 16, 5, 10, 7, 22, 12, 25,
               8, 3, 18, 29, 28, 9, 23, 6, 2, 13, 24, 19)
    fibres = [range(8), (0, 8, 16, 24), (0, 12, 20, 24), (0, 12, 16, 28),
              (0, 8, 20, 28), (0, 14, 22, 24), (0, 13, 16, 29),
              (0, 4, 8, 12, 16, 20, 24, 28)]
    for v in normals:
        fibres.append([x for x in range(32) if bin(v & x).count("1") % 2 == 0])
    differences = [{a ^ b for a, b in combinations(f, 2)} for f in fibres]
    for p, q in combinations(range(32), 2):
        if p ^ q in differences[p] and p ^ q in differences[q]:
            raise AssertionError("progression in completion")
    if len(normals) != 24 or sum(len(set(f)) for f in fibres) != 424:
        raise AssertionError("construction size")
    return 424


def verify():
    # The three omitted nonzero points have rank two or three.
    base = set(range(1, 16))
    for triple in ({1, 2, 3}, {1, 2, 4}):
        if next(covers(base - triple, anchored=True), None) is not None:
            raise AssertionError("twelve anchored points")
    if not any(next(covers(base.difference(holes), anchored=True), None)
               for holes in combinations(sorted(base), 4)):
        raise AssertionError("no anchored lower witness")

    space = set(range(32))
    seven = representatives(7)
    eight = representatives(8)
    if len(seven) != 5 or len(eight) != 8:
        raise AssertionError("unexpected dependence codes")
    for holes in seven:
        if next(covers(space - holes), None) is not None:
            raise AssertionError("twenty-five compatible points")

    census = {}
    for holes in eight:
        count = 0
        for labels in covers(space - holes):
            extension(holes, labels)
            count += 1
        if count:
            census[frozenset(holes)] = count
    if census != {frozenset(range(8)): 4096, frozenset((*range(7), 8)): 512}:
        raise AssertionError("unexpected number of assignments")
    return {"anchored": 11, "compatible": 24, "types": len(seven),
            "eight_types": len(eight), "families": sorted(census.values(), reverse=True),
            "completion": construction()}


if __name__ == "__main__":
    print(json.dumps(verify(), sort_keys=True))
