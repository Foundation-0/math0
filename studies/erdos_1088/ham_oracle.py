"""Independent replay using quadratic truth tables and all four-point subsets."""

from collections import Counter
from itertools import combinations


def _quadratics():
    # The 16 entries are evaluations on the four-bit inputs in numerical order.
    linear = [sum(((i >> j) & 1) << i for i in range(16)) for j in range(4)]
    basis = [65535, *linear]
    words = [0]
    for term in basis + [x & y for x, y in combinations(linear, 2)]:
        words.extend([w ^ term for w in words])
    if len(set(words)) != 2048:
        raise AssertionError("Dependent monomials")
    return words


def _all_quads(block, distance):
    # Identify the doubled pair from each actual rainbow quadruple. For a
    # given triple of pairs, check that all four choices of signs occur.
    labels = sorted({min(w, 65535 - w) for w in block})
    if len(labels) != 16:
        raise AssertionError("Complement pairs")
    bit = {w: 1 << labels.index(min(w, 65535 - w)) for w in block}
    counts = Counter()
    for quad in combinations(block, 4):
        if len({distance[x, y] for x, y in combinations(quad, 2)}) == 6:
            places = [bit[w] for w in quad]
            support = sum(set(places))
            if support.bit_count() != 3:
                raise AssertionError("Rainbow support")
            counts[support, sum(places) - support] += 1
    if set(counts.values()) != {4} or sum(counts.values()) != 512:
        raise AssertionError("Incomplete sign coverage")

    # Carry the exclusions on triples up to all supersets by subset transform.
    blocked = [0] * (1 << len(labels))
    for support, double in counts:
        blocked[support] |= double
    for i in range(len(labels)):
        for mask in range(len(blocked)):
            if mask & (1 << i):
                blocked[mask] |= blocked[mask ^ (1 << i)]
    possible = [0] * 17
    for mask, excluded in enumerate(blocked):
        n = mask.bit_count()
        possible[n] = max(possible[n], (mask & ~excluded).bit_count())
    if possible != [0, 1, 2, 3, 4, 5, 6, 7, 8, 5, 4, 4, 4, 1, 0, 0, 0]:
        raise AssertionError("Maximum number of doubled pairs by support size")
    return dict(lines=len(labels), masks=len(blocked), rainbows=sum(counts.values()),
                maximum=max(n + d for n, d in enumerate(possible)))


def verify_hamming():
    words = _quadratics()
    coordinates = {w: tuple((w >> i) & 1 for i in range(16)) for w in words}
    # Six parity checks cut the block out of the quadratic evaluations.
    block = []
    for w, x in coordinates.items():
        if (x[0] == x[3] == x[7] == x[8] and x[2] == x[6] and x[10] == x[11]
                and x[0] ^ x[2] ^ x[10] ^ x[12] == 0):
            block.append(w)
    if len(block) != 32 or not {65535, 7661, 16335, 11707, 11892} <= set(block):
        raise AssertionError("Block identification")
    short = {w for w, x in coordinates.items() if x[0] == 0}
    full_distances = set()
    short_distances = set()
    local = {}
    members = set(block)
    for u, v in combinations(words, 2):
        d = sum(a != b for a, b in zip(coordinates[u], coordinates[v]))
        full_distances.add(d)
        if u in short and v in short:
            short_distances.add(d)
        if u in members and v in members:
            local[u, v] = d
    expected = {4, 6, 8, 10, 12}
    if len(short) != 1024 or short_distances != expected or full_distances != expected | {16}:
        raise AssertionError("Pair distances before and after shortening")
    return dict(size=len(words), shortened=len(short), **_all_quads(block, local))


if __name__ == "__main__":
    print(verify_hamming())
