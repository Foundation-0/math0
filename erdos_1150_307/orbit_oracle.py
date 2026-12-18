"""Independent order-16 check via affine planes and packed Gram matrices."""
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json


# One four-digit hex code for each row of the five matrices, intended to follow Sloane's had.16.0
# to had.16.4 in file order. Not compared with Sloane's files; orbit.py builds the same rows from
# XOR generators.
DATA = [
    '0000 5555 3333 6666 0f0f 5a5a 3c3c 6969 00ff 55aa 33cc 6699 0ff0 5aa5 3cc3 6996',
    '0000 5555 3333 6666 0f0f 5a5a 3c3c 6969 00ff 56a9 33cc 659a 0ff0 59a6 3cc3 6a95',
    '0000 5555 3333 6666 0f0f 5a5a 3c3c 6969 00ff 0ff0 35ca 3ac5 56a9 59a6 639c 6c93',
    '0000 5555 3333 6666 0f0f 5a5a 3c3c 6969 00ff 17e8 2ed1 39c6 4bb4 5ca3 659a 728d',
    '0000 550f 3333 6655 0f3c 5a66 3c69 695a 00ff 55f0 33cc 66aa 0fc3 5a99 3c96 69a5',
]


def signs(m):
    return tuple(1 if b == '0' else -1 for b in format(m, '016b'))


def lobes(v):
    return tuple(sum(s*t for s, t in zip(v, v[j:])) for j in range(1, len(v)))


def mass(v):
    return sum(pow(z, 2) for z in v)


def project(w):
    """Encode the outer product of a sign vector by two Kronecker substitutions."""
    v = signs(w)
    u = sum(s * 64**j for j, s in enumerate(v))
    return u * sum(s * 64**(16*k) for k, s in enumerate(v))


IDENTITY = 16 * sum(64**(17*j) for j in range(16))


def invariant(a):
    if len(a) != 16 or sum(map(project, a)) != IDENTITY:
        raise AssertionError('column Gram')
    # Count distinct projective products by collecting each pair twice.
    return len({s ^ t for s in a for t in a}) - 1


def pair_cliques(pair, d):
    """Find size-eight cliques. Each vertex represents two rows."""
    graph = [0] * len(pair)
    for j, u in enumerate(pair):
        for k in range(j):
            delta = u ^ pair[k]
            if (delta & d).bit_count() == 4 and (delta & ~d).bit_count() == 4:
                graph[j] |= 1 << k
                graph[k] |= 1 << j

    def expand(selected, allowed, need):
        if need == 0:
            yield tuple(sorted(v for z in selected for v in (z, z ^ d)))
            return
        if allowed.bit_count() < need:
            return
        # A target clique must contain the pivot or a non-neighbour, since
        # nine compatible pairs would span 18 dimensions in dimension 16.
        pivot = allowed.bit_length() - 1
        choices = allowed & ~graph[pivot]
        while choices and allowed.bit_count() >= need:
            j = choices.bit_length() - 1
            allowed ^= 1 << j
            choices ^= 1 << j
            yield from expand(selected + (pair[j],), allowed & graph[j], need - 1)

    yield from expand((), (1 << len(pair)) - 1, 8)


def enumerate_bases(vectors, energy):
    edge_classes = defaultdict(list)
    for u, v in combinations(vectors, 2):
        if (u ^ v).bit_count() == 8:
            edge_classes[u ^ v].append(u)
    target = set()
    weights = dict(zip(vectors, map(project, vectors)))
    halves = defaultdict(list)
    for d, left in edge_classes.items():
        usable = [a for a in left if energy[a] <= 52 and energy[a ^ d] <= 52]
        if len(usable) >= 8:
            target.update(pair_cliques(usable, d))
        # First enumerate affine planes, then combine parallel planes.
        planes = defaultdict(list)
        for u, v in combinations(left, 2):
            if (u ^ d) < v and (u ^ v).bit_count() == (u ^ d ^ v).bit_count() == 8:
                planes[u ^ v].append((u, u ^ d, v, v ^ d))
        for bucket in planes.values():
            for first, second in combinations(bucket, 2):
                if first[-1] >= second[0]:
                    continue
                if any((r ^ second[0]).bit_count() != 8 for r in first):
                    continue
                block = first + second
                value = sum(weights[r] for r in block)
                for mate in halves.get(IDENTITY - value, ()):
                    target.add(tuple(sorted(block + mate)))
                halves[value].append(block)
    return target


def partial_size(words):
    """Greedy colouring upper bounds on clique extensions."""
    neighbourhood = {x: {y for y in words if (x ^ y).bit_count() == 8} for x in words}
    best = 0

    def extend(remaining, n):
        nonlocal best
        best = max(best, n)
        to_paint = remaining.copy()
        order = []
        colour = 0
        while to_paint:
            colour += 1
            independent = to_paint.copy()
            while independent:
                x = independent.pop()
                independent -= neighbourhood[x]
                to_paint.remove(x)
                order.append((x, colour))
        while order:
            x, limit = order.pop()
            if n + limit <= best:
                return
            remaining.remove(x)
            extend(remaining & neighbourhood[x], n + 1)

    extend(set(words), 0)
    return [len(words), best]


def table(h, families, score):
    # The intersection of the row-wise signing sets gives the earliest
    # achievable threshold. Find it by binary search in the energy spectrum.
    scores = sorted(set(score))
    lo, hi = -1, len(scores) - 1
    while hi > lo + 1:
        mid = (lo + hi) // 2
        valid = {x for x, e in enumerate(score) if e <= scores[mid]}
        for x in h:
            valid = {d for d in valid if score[x ^ d] <= scores[mid]}
        if valid:
            hi = mid
        else:
            lo = mid
    threshold = scores[hi]
    signs_ok = [v for v in range(len(score)) if all(score[v ^ w] <= threshold for w in h)]
    energies = defaultdict(list)
    for basis in families:
        energies[max(map(score.__getitem__, basis))].append(basis)
    small = min(energies)
    f = Fraction(16**2, 2 * small)
    return {'q': invariant(h), 'original': list(map(score.__getitem__, h)),
            'fixed_min': threshold, 'fixed_count': len(signs_ok), 'fixed_sign': signs_ok[0],
            'orbit_min': small, 'orbit_count': len(energies[small]),
            'orbit_witness': min(energies[small]),
            'histogram': [(k, len(energies[k])) for k in sorted(energies)],
            'merit': str(f), 'fourth': str(1 + 1 / f)}


def path_ends(w):
    # Recover the algebraic normal form by Boolean Möbius inversion.
    coeff = [int(s < 0) for s in signs(w)]
    for bit in (1, 2, 4, 8):
        for j in range(16):
            if j & bit:
                coeff[j] ^= coeff[j - bit]
    terms = [u for u, a in enumerate(coeff) if a and u.bit_count() > 1]
    degrees = [sum(1 for u in terms if u & (1 << k)) for k in range(4)]
    if len(terms) != 3 or sorted(degrees) != [1, 1, 2, 2]:
        raise AssertionError('quadratic path')
    return {sum(((j >> i) % 2) << (15 - j) for j in range(16))
            for i, degree in enumerate(degrees) if degree == 1}


def check_complementary(families, value, corr):
    by_lobes = set(corr)
    all_paths = {i: path_ends(i) for i, v in enumerate(corr)
                 if tuple(-t for t in v) in by_lobes}
    at_bound = [k for k, s in enumerate(value) if s == 40]
    complements = defaultdict(list)
    for k in at_bound:
        complements[tuple(-j for j in corr[k])].append(k)
    golay = {k for k in at_bound if corr[k] in complements}
    if len(all_paths) != 192:
        raise AssertionError('number of paths')
    lifted = {mass(lobes(signs(k) + signs(k ^ mask ^ flip))) for k in golay
              for mask in all_paths[k] for flip in (0, 65535)}
    if len(lifted) != 1:
        raise AssertionError('doubled energy')
    counts = {}
    for code in sorted(families):
        solutions = sorted(a for a in families[code] if all(value[w] <= 40 for w in a))
        if not solutions:
            continue
        if {w for a in solutions for w in a} != golay:
            raise AssertionError('row support')
        distribution = Counter()
        for i, frame in enumerate(solutions):
            x = frame[0]
            good = []
            for y in complements[corr[x]]:
                d = x ^ y
                if all((r ^ d) in complements[corr[r]] for r in frame):
                    good.append(d)
            if not good or set(good) != {d for d in all_paths[x]
                                         if all(d in all_paths[r] for r in frame)}:
                raise AssertionError('missing common mask')
            if i == 0:
                counts[code] = {'first': sorted(good)}
            distribution[len(good)] += 1
        counts[code]['counts'] = sorted(distribution.items())
    return {'rows': len(golay), 'twists': counts, 'path_rows': len(all_paths),
            'lifted_energy': lifted.pop()}


def solve():
    matrices = [tuple(int(raw, 16) for raw in line.split()) for line in DATA]
    classes = {invariant(a): set() for a in matrices}
    if len(classes) != 5:
        raise AssertionError('invariants')
    corr = [lobes(signs(i)) for i in range(2**15)]
    e = [mass(v) for v in corr]
    small = [w for w in range(len(e)) if e[w] <= 56]
    for sign in (-1, 1):
        selected = [w for w in small if (-1)**signs(w).count(-1) == sign]
        for solution in enumerate_bases(selected, e):
            classes[invariant(solution)].add(solution)
    serial = bytearray()
    for q in sorted(classes):
        for seq in sorted(classes[q]):
            serial.append(q)
            for u in seq:
                serial.extend(divmod(u, 256))
    # Rudin-Shapiro signs via the parity of overlapping 11 pairs.
    rs = [(-1)**((i & (i >> 1)).bit_count()) for i in range(16)]
    b = [1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1]
    return {'controls': {'rs16': mass(lobes(rs)), 'barker13': mass(lobes(b)),
                         'random16': sum(e) // len(e)},
            'classes': [table(a, classes[invariant(a)], e) for a in matrices],
            'strict': partial_size([v for v in small if e[v] < 40]),
            'golay': check_complementary(classes, e, corr),
            'census_sha256': sha256(serial).hexdigest()}


if __name__ == '__main__':
    print(json.dumps(solve(), sort_keys=True))
