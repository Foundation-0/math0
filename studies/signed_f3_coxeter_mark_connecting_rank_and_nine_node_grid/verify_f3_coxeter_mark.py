"""Derive the certificate by elimination, group enumeration and direct checks."""
import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
import json
import os
from pathlib import Path
import stat
import sys


class Invalid(ValueError):
    pass


def require(test, detail):
    if not test:
        raise Invalid(detail)


def reject_float(value):
    raise Invalid("noninteger JSON number")


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n"


def walk(path):
    path = Path(path).absolute()
    here = Path(path.anchor)
    mode = os.lstat(here).st_mode
    for part in path.parts[1:]:
        require(stat.S_ISDIR(mode), "non-directory path component")
        if part == "..":
            here = here.parent
        else:
            here = here.joinpath(part)
        mode = os.lstat(here).st_mode
        require(not stat.S_ISLNK(mode), "symbolic path component")
    return here


def unit(n, j):
    return tuple(int(i == j) for i in range(n))


def eye(n):
    return tuple(unit(n, i) for i in range(n))


def transpose(rows):
    return tuple(zip(*rows, strict=True))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def mm(a, b):
    columns = transpose(b)
    return tuple(tuple(dot(row, col) % 3 for col in columns) for row in a)


def shifted(a, s):
    return tuple(tuple((entry - s * (i == j)) % 3 for j, entry in enumerate(row))
                 for i, row in enumerate(a))


def rank(rows, rational=False):
    pivots = {}
    for original in rows:
        row = list(map(Fraction, original)) if rational else [v % 3 for v in original]
        for j, value in enumerate(row):
            if not value:
                continue
            if j not in pivots:
                inverse = Fraction(1, value) if rational else value
                pivots[j] = [v * inverse for v in row] if rational else [
                    v * inverse % 3 for v in row]
                break
            pivot = pivots[j]
            row[j:] = [a - value * b for a, b in zip(row[j:], pivot[j:], strict=True)]
            if not rational:
                row[j:] = [v % 3 for v in row[j:]]
    return len(pivots)


def eig(a):
    return tuple(len(a) - rank(shifted(a, sign)) for sign in (1, -1))


def transposition(n, i):
    g = list(range(n))
    g[i:i + 2] = (i + 1, i)
    return tuple(g)


def permute(g, vector):
    result = [0] * len(g)
    for i, entry in enumerate(vector):
        result[g[i]] = entry
    return tuple(result)


def augmentation(n):
    return tuple(tuple(int(i == j) - int(i == n - 1) for i in range(n))
                 for j in range(n - (2 if n % 3 == 0 else 1)))


def quotient(vector):
    n = len(vector)
    if n % 3 == 0:
        return tuple((u - vector[-2]) % 3 for u in vector[:-2])
    return vector[:-1]


def permutation_matrix(g):
    return transpose([quotient(permute(g, v)) for v in augmentation(len(g))])


def coxeter(n):
    d = len(augmentation(n))
    m = n - 1
    gs = [transposition(n, i) for i in range(m)]
    matrices = [permutation_matrix(g) for g in gs]
    relations = []
    for i in range(m):
        for j in range(i, m):
            word = (i, i) if i == j else (i, j) * (3 if j == i + 1 else 2)
            prefix = eye(d)
            rows = [[0] * (m * d) for _ in range(d)]
            for k in word:
                for r, vector in enumerate(prefix):
                    for c, value in enumerate(vector):
                        rows[r][k * d + c] += value
                prefix = mm(prefix, matrices[k])
            require(prefix == eye(d), "Coxeter action")
            relations.extend(rows)
    coboundaries = transpose([row for a in matrices for row in shifted(a, 1)])
    mark = tuple(v for g in gs for v in quotient(
        tuple(a - b for a, b in zip(permute(g, unit(n, 0)), unit(n, 0), strict=True))))
    require(all(dot(row, mark) % 3 == 0 for row in relations), "mark relation")
    boundary = rank(coboundaries)
    return [n, d, m * d - rank(relations), boundary, rank((*coboundaries, mark)) - boundary]


def partitions(total, least=1):
    if total == 0:
        yield ()
    for size in range(least, total + 1):
        for rest in partitions(total - size, size):
            yield (size, *rest)


def cycle_permutation(lengths):
    offset = 0
    g = []
    for length in lengths:
        g.extend(range(offset + 1, offset + length))
        g.append(offset)
        offset += length
    return tuple(g)


def cycles():
    types = {t for n in (6, 9, 12) for t in partitions(n)}
    for n in range(12, 43, 6):
        types.update(((2, n - 2), (1, n - 1), (1, 1, 1, n - 3)))
    for n in range(9, 34, 6):
        types.update(((1, n - 1), (1, 1, n - 2)))
    return [[lengths, eig(permutation_matrix(cycle_permutation(lengths)))]
            for lengths in sorted(types, key=lambda x: (sum(x), x))]


def dual_matrix(f):
    n = len(f)
    rows = [[*left, *right] for left, right in zip(transpose(f), eye(n), strict=True)]
    for i in range(n):
        j = next(k for k in range(i, n) if rows[k][i])
        rows[i], rows[j] = rows[j], rows[i]
        rows[i] = [x * rows[i][i] % 3 for x in rows[i]]
        for j in range(n):
            if j != i:
                rows[j] = [(a - rows[j][i] * b) % 3
                           for a, b in zip(rows[j], rows[i], strict=True)]
    return tuple(tuple(row[n:]) for row in rows)


def connecting(f, k):
    n = len(f)
    b = tuple(row[k:] for row in f[k:])
    require(all(not any(row[:k]) for row in f[k:]), "stable filtration")
    block = shifted(mm(f, f), 1)[:k]
    subrank = rank(row[:k] for row in block)
    return tuple(rank((*block, *((0,) * k + row for row in shifted(b, sign))))
                 - rank(shifted(b, sign)) - subrank for sign in (1, -1))


@lru_cache(maxsize=32)
def diagonal_nullities(a, b):
    return tuple(x + y for x, y in zip(eig(a), eig(b), strict=True))


def nullity_boundary(f, k):
    # Exactness on each signed fixed space identifies the boundary rank
    # with the fixed dimensions of submodule and quotient minus the middle.
    a = tuple(row[:k] for row in f[:k])
    b = tuple(row[k:] for row in f[k:])
    return tuple(ab - w for ab, w in zip(diagonal_nullities(a, b), eig(f), strict=True))


def extend(a, b, c):
    return tuple(x + y for x, y in zip(a, c, strict=True)) + tuple(
        (0,) * len(a) + row for row in b)


def both_boundaries(f, k, boundary=connecting):
    order = (*range(k, len(f)), *range(k))
    dual = dual_matrix(f)
    reversed_dual = tuple(tuple(dual[i][j] for j in order) for i in order)
    return boundary(f, k), boundary(reversed_dual, len(f) - k)[::-1]


def alternating(n, interleaved=False):
    half = n // 2
    return tuple(tuple((int(j == (i ^ 1)) * (1 if i % 2 == 0 else 2)) if interleaved else
                       (int(j == (i + half) % n) * (1 if i < half else 2))
                       for j in range(n)) for i in range(n))


def verify_multiplier(a, form):
    require(mm(transpose(a), mm(form, a)) ==
            tuple(tuple(-v % 3 for v in row) for row in form), "minus multiplier")


def connection_cases():
    b = ((1, 0), (0, 2))
    a_models = (((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 2, 0), (0, 0, 0, 2)),
                ((1, 1, 0, 0), (0, 1, 0, 0), (0, 0, 2, 0), (0, 0, 1, 2)))
    results = []
    for a in a_models:
        verify_multiplier(a, alternating(4))
        dim = eig(a)
        hist = Counter()
        for values in product(range(3), repeat=8):
            c = tuple(values[i:i + 2] for i in range(0, 8, 2))
            d, e = both_boundaries(extend(a, b, c), 4, nullity_boundary)
            transverse = tuple(size - entry for size, entry in zip(dim, d, strict=True))
            hist[d + e + transverse] += 1
        results.append([dim, [[*key, count] for key, count in sorted(hist.items())]])
    return results


def branch_cases():
    a = ((1, 0, 0, 0), (0, 2, 0, 0), (0, 0, 0, 1), (0, 0, 1, 2))
    verify_multiplier(a, alternating(4, interleaved=True))
    results = []
    dim = eig(a)
    for n in range(9, 34, 6):
        for axis, lengths in ((1, (1, n - 1)), (0, (1, 1, n - 2))):
            g = cycle_permutation(lengths)
            b = permutation_matrix(g)
            tp, tm = eig(b)
            translated = tuple(permute(g, v) for v in augmentation(n))
            for active in (0, 1):
                c = tuple(tuple((-active * (v[1] - v[2]) * (axis == r)) % 3
                                for v in translated) for r in range(4))
                d, e = both_boundaries(extend(a, b, c), 4)
                for v_type in ((2, 10), (1, 11), (1, 1, 1, 9)):
                    vp, vm = eig(permutation_matrix(cycle_permutation(v_type)))
                    results.append([n, lengths, active, list(v_type), d, e,
                                    [dim[0] - d[0], dim[1] - d[1]],
                                    [vm - vp, tm - tp + d[0] - d[1]]])
    return results


def encode(vector):
    index = 0
    for digit in vector:
        index = 3 * index + digit
    return index


def symplectic():
    vectors = tuple(product(range(3), repeat=4))
    form = alternating(4)
    nonzero = vectors[1:]
    lines = [v for v in nonzero if next(x for x in v if x) == 1]
    basis = tuple(map(encode, eye(4)))

    def pairing(v, u):
        return dot(v, tuple(dot(row, u) for row in form)) % 3

    def action(v, parameter=1):
        return tuple(encode(tuple((x + parameter * pairing(u, v) * y) % 3
                                  for x, y in zip(u, v, strict=True))) for u in vectors)

    def compose(left, right):
        return tuple(left[i] for i in right)

    forward = {v: action(v) for v in lines}
    backward = {v: action(v, 2) for v in lines}
    identity = tuple(range(len(vectors)))
    orders = {len({identity, t, compose(t, t)}) for t in forward.values()}
    orthogonal = 0
    commutators = set()
    for x, y in product(lines, repeat=2):
        tx, ty = forward[x], forward[y]
        require(compose(tx, backward[x]) == identity and compose(compose(tx, tx), tx) == identity,
                "transvection order")
        if x != y and pairing(x, y) == 0:
            plus = tuple((a + b) % 3 for a, b in zip(x, y, strict=True))
            minus = tuple((a - b) % 3 for a, b in zip(x, y, strict=True))
            require(compose(action(plus), action(minus)) ==
                    compose(backward[x], backward[y]), "orthogonal transvection identity")
            orthogonal += 1
        if pairing(x, y):
            commutators.add(compose(compose(compose(tx, ty), backward[x]), backward[y]))

    def closure(generators):
        known = {basis}
        queue = [basis]
        for g in queue:
            for s in generators:
                h = compose(s, g)
                if h not in known:
                    known.add(h)
                    queue.append(h)
        return known

    def generated_order(candidates):
        generators = []
        known = {basis}
        for g in sorted(candidates):
            if compose(g, basis) not in known:
                generators.append(g)
                known = closure(generators)
        return len(known)

    group_order = generated_order(forward.values())
    derived_order = generated_order(commutators)
    require(group_order == derived_order, "commutator generation")
    require(len(orders) == 1, "common transvection order")
    return [len(lines), orthogonal, group_order, derived_order, orders.pop()]


def translation():
    # Central-minus fixed dimensions: z0 acts by -I on U and trivially on
    # the label quotient, so fixed vectors obey -v = v. The third entry is
    # the fixed dimension of homomorphisms from the label quotient to U.
    dim = 4
    n = 6
    minus = tuple(tuple(2 * v for v in row) for row in eye(dim))
    central_rank = rank(shifted(minus, 1))
    qdim = n - 1
    constraints = []
    for i in range(n - 1):
        g = transposition(n, i)
        columns = []
        for j in range(qdim):
            v = permute(g, unit(n, j))
            columns.append(tuple((v[k] - v[-1] - (k == j)) % 3 for k in range(qdim)))
        constraints.extend(transpose(columns))
    return [dim - central_rank, qdim - rank(constraints),
            dim * qdim - central_rank * qdim]


def margins_for(a, b):
    d = sum(a)
    if not d:
        return (0,) * 9
    if a.count(0) == 2:
        return tuple(y if x else 0 for x in a for y in b)
    if b.count(0) == 2:
        return tuple(x if y else 0 for x in a for y in b)
    return tuple(0 if x and y else x or y or -d for x in a for y in b)


def grid_actions():
    perms = tuple(permutations(range(3)))
    return sorted({tuple(3 * p[i] + q[j] if not exchange else 3 * p[j] + q[i]
                         for i in range(3) for j in range(3))
                   for p, q, exchange in product(perms, perms, (0, 1))})


def transport(g, a, b):
    image = [0] * 6
    exchange = g[0] // 3 == g[3] // 3
    for i in range(3):
        if exchange:
            image[3 + g[3 * i] % 3] = a[i]
            image[g[i] // 3] = b[i]
        else:
            image[g[3 * i] // 3] = a[i]
            image[3 + g[i] % 3] = b[i]
    return tuple(image[:3]), tuple(image[3:])


def invariant_nonnegative_count(a, b):
    # Count nonnegative integer matrices with margins a, b that are
    # invariant under every independent swap of equal-margin rows and
    # equal-margin columns.
    d = sum(a)
    count = 0
    for entries in product(range(d + 1), repeat=9):
        matrix = [entries[3 * i:3 * i + 3] for i in range(3)]
        if any(sum(matrix[i]) != a[i] for i in range(3)):
            continue
        if any(sum(matrix[i][j] for i in range(3)) != b[j] for j in range(3)):
            continue
        if any(matrix[i][j] != matrix[i2][j] for i in range(3) for i2 in range(3)
               if a[i] == a[i2] for j in range(3)):
            continue
        if any(matrix[i][j] != matrix[i][j2] for j in range(3) for j2 in range(3)
               if b[j] == b[j2] for i in range(3)):
            continue
        count += 1
    return count


def margins():
    actions = grid_actions()
    rows = []
    for d in range(9):
        triples = [(i, j, d - i - j) for i in range(d + 1) for j in range(d - i + 1)]
        matrices = {(a, b): margins_for(a, b) for a, b in product(triples, repeat=2)
                    if (a + b).count(0) >= 2}
        negatives = mass = checks = 0
        for (a, b), matrix in matrices.items():
            require(tuple(sum(matrix[i:i + 3]) for i in range(0, 9, 3)) == a and
                    tuple(sum(matrix[i::3]) for i in range(3)) == b, "margin sums")
            negatives += sum(x < 0 for x in matrix)
            mass += sum(map(abs, matrix))
            for g in actions:
                target = matrices[transport(g, a, b)]
                require(matrix == tuple(target[g[i]] for i in range(9)), "slot equivariance")
                checks += 1
        rows.append([d, len(matrices), negatives, mass, checks])
    control = margins_for((0, 1, 1), (0, 1, 1))
    return [rows, control, invariant_nonnegative_count((0, 1, 1), (0, 1, 1))]


def grid_groups():
    actions = grid_actions()
    index = {g: i for i, g in enumerate(actions)}
    table = [[index[tuple(g[j] for j in h)] for h in actions] for g in actions]
    identity = index[tuple(range(9))]
    subsets = {frozenset((identity,)): ()}
    queue = list(subsets)
    for h in queue:
        for g in range(len(actions)):
            if g in h:
                continue
            generators = (*subsets[h], g)
            known = set(h)
            todo = list(h)
            for x in todo:
                for y in generators:
                    t = table[y][x]
                    if t not in known:
                        known.add(t)
                        todo.append(t)
            key = frozenset(known)
            if key not in subsets:
                subsets[key] = generators
                queue.append(key)
    hist = Counter()
    for h in queue:
        orbits = {frozenset(actions[g][p] for g in h) for p in range(9)}
        sizes = tuple(sorted(map(len, orbits)))
        side_order = sum(actions[g][0] // 3 != actions[g][3] // 3 for g in h)
        for orbit in orbits:
            p = min(orbit)
            stabilizer = sum(actions[g][p] == p for g in h)
            require(len(orbit) * stabilizer == len(h), "orbit stabilizer")
        require(len(orbits) == 1 or min(sizes) <= 3, "small grid orbit")
        hist[len(h), side_order, sizes] += 1
    return [[order, side, sizes, count] for (order, side, sizes), count in sorted(hist.items())]


def geometry():
    def norm(v):
        return tuple(a - b for a, b in zip(v, unit(6, 5), strict=True))

    tangent = [norm(unit(6, i)) for i in range(5)]
    nodes = tuple(tuple(a - b for a, b in zip(unit(6, i), unit(6, j), strict=True))
                  for i, j in product(range(3), range(3, 6)))
    planes = tuple(((1,) * 6, unit(6, i), unit(6, j))
                   for i, j in product(range(3), range(3, 6)))
    hessian_ranks = []
    for v in nodes:
        hessian = [[0] * 6 for _ in range(6)]
        for offset, sign in ((0, 1), (3, -1)):
            for i, j, k in permutations(range(offset, offset + 3)):
                require(v[j] * v[k] == 0, "singularity equation")
                hessian[i][j] = sign * v[k]
        hessian_ranks.append(rank(([dot(x, [dot(row, y) for row in hessian])
                                    for y in tangent] for x in tangent), rational=True))
    graph = {pair for pair in combinations(range(len(planes)), 2)
             if rank((*planes[pair[0]], *planes[pair[1]]), rational=True) == 4}
    cliques = sum(all(edge in graph for edge in combinations(triple, 2))
                  for triple in combinations(range(len(planes)), 3))
    incidence = sorted(sum(all(dot(row, v) == 0 for row in plane) for v in nodes)
                       for plane in planes)
    aux = Counter()
    patterns = set()
    for p in permutations(range(3)):
        matrix = tuple(unit(3, i) for i in p)
        require(all(x * y == 0 for row in (*matrix, *transpose(matrix))
                    for x, y in combinations(row, 2)), "auxiliary singularity")
        patterns.add(matrix)
        aux[sum(p[i] > p[j] for i, j in combinations(range(3), 2)) % 2] += 1
    for g in grid_actions():
        parity_images = {0: set(), 1: set()}
        for matrix in patterns:
            p = tuple(row.index(1) for row in matrix)
            slots = {g[3 * i + p[i]] for i in range(3)}
            q = tuple(next(j for j in range(3) if 3 * i + j in slots) for i in range(3))
            parity = sum(p[i] > p[j] for i, j in combinations(range(3), 2)) % 2
            target = sum(q[i] > q[j] for i, j in combinations(range(3), 2)) % 2
            parity_images[parity].add(target)
        require(all(len(images) == 1 for images in parity_images.values()), "parity triples")
    return [len(nodes), sorted(hessian_ranks), len(planes), incidence,
            len(graph), cliques, len(patterns), [aux[0], aux[1]]]


def inertia():
    counts = {(a, b): sum((a * x + b - x) % 3 == 0 for x in range(3))
              for a in (1, 2) for b in range(3)}

    def sheet_fixed(rhs_degree):
        # Sheets are exponent pairs (i, e) with x = zeta^i w^e times a
        # constant; the deck substitution w -> zeta w sends (i, e) to
        # (i + e, e), so the induced map on sheet indices is i -> i + e.
        require(rhs_degree % 3 == 0, "sheet degree")
        return counts[(1, (rhs_degree // 3) % 3)]

    return [sorted(counts.values()), sheet_fixed(3), sheet_fixed(0),
            sum(x * x * x % 4 == 2 for x in range(4)),
            sum(x * x * x % 9 == 2 for x in range(9))]


def derive():
    return {"cohomology": [coxeter(n) for n in (3, 4, 5, 6, 7, 8, 9, 12)],
            "cycles": cycles(), "connecting": connection_cases(), "branch_rows": branch_cases(),
            "symplectic": symplectic(), "translation": translation(), "margins": margins(),
            "grid_groups": grid_groups(), "geometry": geometry(), "inertia": inertia()}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", default=str(Path(__file__).parent))
    parser.add_argument("--derive", action="store_true")
    args = parser.parse_args()
    try:
        walk(__file__)
        root = walk(args.root)
        require(root.is_dir(), "root directory")
        for key in ("TMPDIR", "TEMP", "TMP"):
            if os.environ.get(key):
                candidate = walk(os.environ[key])
                require(not candidate.is_relative_to(root), "temporary path inside root")
        if args.derive:
            print(canonical(derive()), end="")
            return 0
        path = walk(root.joinpath("CERTIFICATES.json"))
        require(stat.S_ISREG(os.lstat(path).st_mode), "regular certificate")
        raw = path.read_bytes()
        decoded = json.loads(raw, parse_float=reject_float, parse_constant=reject_float)
        if raw != canonical(decoded).encode() or raw != canonical(derive()).encode():
            print("CERTIFICATE MISMATCH", file=sys.stderr)
            return 4
        print("EXACT CERTIFICATE PASS")
        return 0
    except (Invalid, OSError, UnicodeError, json.JSONDecodeError) as error:
        print("REJECTED " + (str(error) if isinstance(error, Invalid) else type(error).__name__),
              file=sys.stderr)
        return 3


if __name__ == "__main__":
    sys.exit(main())
