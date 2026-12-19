"""Classify the omitted indices by affine frames, then propagate linear equations."""

from functools import cache
from itertools import combinations, permutations


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def frames(holes, dim):
    """All images obtained by sending an ordered affine basis to the standard one."""
    for origin in holes:
        for axes in permutations(holes - {origin}, dim):
            inverse = {0: 0}
            for i, axis in enumerate(axes):
                step = origin ^ axis
                if step in inverse:
                    break
                inverse.update({x ^ step: y + (1 << i) for x, y in inverse.items()})
            else:
                yield frozenset(inverse[x ^ origin] for x in holes)


def models(k):
    for d in (3, 4, 5):
        frame = {0} | {1 << i for i in range(d)}
        seen = set()
        for extra in combinations(sorted(set(range(1 << d)) - frame), k - len(frame)):
            holes = frozenset(frame.union(extra))
            if holes not in seen:
                seen.update(frames(holes, d))
                yield holes


def odd(x, y):
    return (x & y).bit_count() % 2


ONE = [sum(1 << y for y in range(32) if odd(x, y)) for x in range(32)]


def assignments(points, anchor=False):
    # At p store a bit for each possible v_p. Choosing v_p may impose a
    # single equation on v_q, which is just an intersection of two masks.
    initial = {}
    for p in points:
        if anchor:
            initial[p] = ONE[p] & 65535
        else:
            initial[p] = sum(1 << v for v in range(1, 32)
                             if sum(odd(v, p ^ q) for q in points) >= len(points) - 12)
    chosen = {}

    def visit(domains):
        if not domains:
            yield chosen.copy()
            return
        p = min(domains, key=lambda q: domains[q].bit_count())
        choices = domains.pop(p)
        while choices:
            bit = choices & -choices
            choices -= bit
            nxt = domains.copy()
            for q, allowed in domains.items():
                direction = ONE[p ^ q]
                if not bit & direction:
                    nxt[q] = allowed & direction
                    if not nxt[q]:
                        break
            else:
                chosen[p] = bit.bit_length() - 1
                yield from visit(nxt)
                del chosen[p]

    yield from visit(initial)


@cache
def can_reach_five(banned):
    # A translated fibre has 0. Try to adjoin a four-clique to it.
    pool = [x for x in range(1, 32) if x not in banned]
    for a, b in combinations(pool, 2):
        if a ^ b in banned:
            continue
        rest = [c for c in pool if c > b and a ^ c not in banned and b ^ c not in banned]
        if any(c ^ d not in banned for c, d in combinations(rest, 2)):
            return True
    return False


@cache
def compulsory(banned, directions):
    require(any(a ^ b in banned for a, b in combinations(banned, 2)), "triangle")
    return {x for x in directions if not can_reach_five(banned | {x})}


def extension(holes, normals):
    must = {}
    for q in holes:
        banned = frozenset(q ^ p for p, v in normals.items() if not odd(q ^ p, v))
        must[q] = compulsory(banned, frozenset(p ^ q for p in holes - {q}))
    # Independent subsets of the obstruction graph have size at most two.
    for triple in combinations(holes, 3):
        require(any(p ^ q in must[p] & must[q] for p, q in combinations(triple, 2)),
                "three fibres could all exceed four")


def build():
    data = {7: 3, 11: 5, 19: 14, 20: 1, 14: 3, 30: 24, 25: 2, 28: 30,
            22: 18, 12: 12, 16: 7, 13: 25, 9: 31, 15: 10, 10: 22, 17: 8,
            21: 20, 23: 27, 24: 11, 18: 29, 26: 4, 27: 17, 29: 13, 31: 23}
    result = {p: {x for x in range(32) if not odd(x, v)} for p, v in data.items()}
    result.update({0: {0, 3, 8, 11}, 1: set(range(8)), 2: {0, 7, 10, 13},
                   3: {0, 5, 11, 14}, 4: {0, 1, 12, 13}, 5: {0, 5, 8, 13},
                   6: {0, 4, 10, 14}, 8: set(range(8))})
    return result


def check_set(fibres):
    require(set(fibres) == set(range(32)) and sum(map(len, fibres.values())) == 424,
            "wrong construction size")
    # Double the step from an arbitrary first point to an arbitrary second.
    for p, q in combinations(range(32), 2):
        shift = p ^ q
        if any(x ^ shift in fibres[p] for x in fibres[p]):
            require(all(y ^ shift not in fibres[q] for y in fibres[q]), "four distinct terms")


def verify():
    base = set(range(1, 16))
    for holes in ({1, 2, 3}, {1, 2, 4}):
        require(next(assignments(base - holes, True), None) is None, "anchored twelve")
    require(next(assignments(base - {1, 2, 3, 4}, True), None) is not None, "eleven")
    census = []
    sizes = []
    for k in (7, 8):
        reps = list(models(k))
        sizes.append(len(reps))
        for holes in reps:
            count = 0
            for normals in assignments(set(range(32)) - holes):
                require(k == 8, "twenty-five")
                extension(holes, normals)
                count += 1
            if count:
                census.append(count)
    check_set(build())
    require(sizes == [5, 8] and sorted(census) == [512, 4096], "wrong census")
    return dict(anchored=11, compatible=24, types=sizes[0], eight_types=sizes[1],
                families=sorted(census, reverse=True), completion=424)
