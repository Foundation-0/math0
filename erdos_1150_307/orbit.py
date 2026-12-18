"""Order-16 Hadamard orbit census by affine blocks and paired rows."""
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, permutations
import json


def check(flag, detail):
    if not flag:
        raise AssertionError(detail)


def representatives():
    """Five order-16 Hadamard matrices, first sign in the high bit.

    They are built from XOR generators (the fifth as a reordered transpose of the fourth) to
    stand for the classes had.16.0 through had.16.4 on Sloane's Hadamard page, in that order.
    Nothing here compares them with Sloane's files. orbit_oracle.py holds the same rows as a hex
    table, and check.py requires both programs to give the same full report.
    The class minima B_i do not depend on the row or column order. The quantities S_i, the
    statements about rows 10 and 14 and the ratio 31/15 do depend on it, so they are statements
    about these matrices as constructed here.
    """
    matrices = []
    for generators in [(85, 51, 15), (86, 51, 15), (15, 53, 86), (23, 46, 75)]:
        lower = [0]
        for g in generators:
            lower += [x ^ g for x in lower]
        upper = [0, 85, 51, 102, 15, 90, 60, 105]
        matrices.append([x * 257 for x in upper] +
                        [(x << 8) | (255 ^ x) for x in lower])
    matrices.append([sum(((x >> j) & 1) << i for i, x in enumerate(reversed(matrices[3])))
                     for j in reversed(range(16))])
    return matrices


def correlation(word, n):
    return tuple(n - k - 2 * (((word >> k) ^ word) & ((1 << (n - k)) - 1)).bit_count()
                 for k in range(1, n))


def norm2(v):
    return sum(x*x for x in v)


def signature(rows):
    check(len(rows) == 16 and all(0 <= x < 32768 for x in rows), 'row encoding')
    delta = {x ^ y for x, y in combinations(rows, 2)}
    check(all(d.bit_count() == 8 for d in delta), 'orthogonality')
    return len(delta)


def strict_bound(energies):
    """Maximum mutually orthogonal subset with all energies below 40."""
    vertices = [w for w, e in enumerate(energies) if e < 40]
    adjacency = [sum(1 << i for i, u in enumerate(vertices) if (w ^ u).bit_count() == 8)
                 for w in vertices]
    record = []

    def visit(chosen, live):
        if len(chosen) > len(record):
            record[:] = chosen
        while len(chosen) + live.bit_count() > len(record):
            flag = live & -live
            live ^= flag
            i = flag.bit_length() - 1
            visit(chosen + [vertices[i]], live & adjacency[i])

    visit([], (1 << len(vertices)) - 1)
    return [len(vertices), len(record)]


def census(rows, energies):
    """All two-block matrices through 56, all paired matrices through 52."""
    bits = {x: 1 << i for i, x in enumerate(rows)}
    near = {x: sum(bits[y] for y in rows if (x ^ y).bit_count() == 8) for x in rows}
    pairs = defaultdict(list)
    for x, y in combinations(rows, 2):
        if (x ^ y).bit_count() == 8:
            pairs[x ^ y].append(x)
    frames = set()
    blocks = defaultdict(list)

    def complete(part, available, d):
        if len(part) == 8:
            frames.add(tuple(sorted(part + [x ^ d for x in part])))
            return
        while len(part) + available.bit_count() >= 8:
            bit = available & -available
            available ^= bit
            x = rows[bit.bit_length() - 1]
            tail = available & near[x] & near[x ^ d]
            if len(part) + tail.bit_count() >= 7:
                complete(part + [x], tail, d)

    for d, starts in pairs.items():
        if len(starts) < 4:
            continue
        pool = sum(bits[x] for x in starts if max(energies[x], energies[x ^ d]) <= 52)
        complete([], pool, d)
        # A sorted affine block consists of four consecutive d-pairs.
        mask = sum(bits[x] for x in starts)
        for x in starts:
            seconds = mask & near[x] & near[x ^ d] & -bits[x ^ d]
            while seconds:
                b = seconds & -seconds
                seconds ^= b
                y = rows[b.bit_length() - 1]
                thirds = seconds & near[y] & near[y ^ d] & -bits[y ^ d]
                while thirds:
                    c = thirds & -thirds
                    thirds ^= c
                    z = rows[c.bit_length() - 1]
                    h = x ^ y ^ z
                    if h <= (z ^ d) or h not in bits or (h ^ d) not in bits:
                        continue
                    half = x, x ^ d, y, y ^ d, z, z ^ d, h, h ^ d
                    # Each three-bit column pattern occurs twice. Encode the
                    # two positions as a mask and their relative sign by its sign.
                    e, f = x ^ y, x ^ z
                    groups = defaultdict(int)
                    for j in range(16):
                        groups[(d >> j & 1, e >> j & 1, f >> j & 1)] |= 1 << j
                    check(len(groups) == 8 and all(p.bit_count() == 2 for p in groups.values()),
                          'column pairs')
                    key = tuple(sorted(p if (x & p).bit_count() == 1 else -p
                                       for p in groups.values()))
                    opposite = tuple(-p for p in reversed(key))
                    for other in blocks.get(opposite, ()):
                        frames.add(tuple(sorted(half + other)))
                    blocks[key].append(half)
    return frames


def summaries(matrix, frames, energies):
    base = [energies[x] for x in matrix]
    masks = [max(energies[x ^ d] for x in matrix) for d in range(32768)]
    check(sum(masks) >= 120 * len(masks), 'mean maximum')
    optimum = min(masks)
    orbit = Counter(max(energies[x] for x in a) for a in frames)
    bound = min(orbit)
    example = min(a for a in frames if max(energies[x] for x in a) == bound)
    return dict(q=signature(matrix), original=base, fixed_min=optimum,
                fixed_count=masks.count(optimum), fixed_sign=masks.index(optimum),
                orbit_min=bound, orbit_count=orbit[bound], orbit_witness=example,
                histogram=sorted(orbit.items()), merit=str(Fraction(128, bound)),
                fourth=str(Fraction(128 + bound, 128)))


def endpoints():
    bits = (21845, 13107, 3855, 255)
    labels = {}
    for a, b, c, d in permutations(bits):
        if a > d:
            continue
        form = (a & b) ^ (b & c) ^ (c & d)
        for m in range(16):
            w = form
            for i in range(4):
                if (m >> i) & 1:
                    w ^= bits[i]
            labels[w] = {a, d}
    return labels


def golay(frames, ac, energies):
    reverse = defaultdict(set)
    for w, v in enumerate(ac):
        reverse[v].add(w)
    partners = {x: {x ^ y for y in reverse[tuple(-s for s in v)]}
                for x, v in enumerate(ac)}
    paths = endpoints()
    check(len(paths) == 192 and set(paths) == {x for x in partners if partners[x]},
          'quadratic path support')
    words = {w for w in paths if energies[w] == 40}
    result = {}
    for q in (15, 27):
        optimal = sorted(a for a in frames[q] if max(energies[x] for x in a) == 40)
        check(set().union(*optimal) == words, 'Golay row support')
        options = [sorted(set.intersection(*(partners[x] for x in a))) for a in optimal]
        for basis, masks in zip(optimal, options):
            common = set.intersection(*(paths[r] for r in basis))
            check(common and sorted(common) == masks, 'common path endpoints')
            for d in masks:
                for x in basis:
                    for tail in (x ^ d, x ^ d ^ 65535):
                        check(norm2(correlation((x << 16) | tail, 32)) == 176, 'doubling')
        result[q] = dict(counts=sorted(Counter(map(len, options)).items()),
                         first=options[0])
    return dict(rows=len(words), twists=result, path_rows=len(paths), lifted_energy=176)


def controls():
    p = q = '0'
    for _ in range(4):
        p, q = p + q, p + ''.join('1' if s == '0' else '0' for s in q)
    a, b = (correlation(int(v, 2), 16) for v in (p, q))
    check(all(x + y == 0 for x, y in zip(a, b)), 'complementary pair')
    barker = correlation(0b0000011001010, 13)
    check(max(map(abs, barker)) == 1, 'Barker sidelobe')
    return dict(rs16=norm2(a), barker13=norm2(barker), random16=16 * 15 // 2)


def solve():
    ac = [correlation(x, 16) for x in range(32768)]
    energies = list(map(norm2, ac))
    check(sum(energies) == 120 * 32768, 'random control')
    matrices = representatives()
    classes = {signature(m): set() for m in matrices}
    check(len(classes) == 5, 'duplicate orbit')
    for parity in range(2):
        rows = [x for x, e in enumerate(energies) if e <= 56 and x.bit_count() % 2 == parity]
        for frame in census(rows, energies):
            classes[signature(frame)].add(frame)
    report = [summaries(m, classes[signature(m)], energies) for m in matrices]
    check([a['orbit_min'] for a in report] == [40, 40, 48, 56, 52], 'orbit minima')
    check([a['orbit_count'] for a in report] == [136, 168, 9, 4, 2], 'orbit counts')
    check([a['fixed_min'] for a in report] == [40, 72, 88, 96, 104], 'fixed minima')
    digest = sha256()
    for q, frames in sorted(classes.items()):
        for frame in sorted(frames):
            digest.update(bytes([q]) + b''.join(x.to_bytes(2, 'big') for x in frame))
    return dict(classes=report, controls=controls(), strict=strict_bound(energies),
                golay=golay(classes, ac, energies), census_sha256=digest.hexdigest())


if __name__ == '__main__':
    print(json.dumps(solve(), sort_keys=True))
