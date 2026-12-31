#!/usr/bin/env python3
"""Recompute the rigidity classification without reading the primary or its certificate."""
from functools import cache
from hashlib import sha256
from itertools import combinations
from math import comb, isqrt
import sys


class OracleFailure(Exception):
    pass


def demand(condition, detail):
    if not condition:
        raise OracleFailure(detail)


def triangle(n):
    return comb(n + 1, 2)


def missing(parts):
    return sum(comb(size, 2) for size in parts)


def multiplicity_limit(mass, cap):
    """Maximum cost with this cap, even if the remainder is allowed to be one."""
    if cap < 2:
        return 0
    blocks, rest = divmod(mass, cap)
    return blocks * comb(cap, 2) + comb(rest, 2)


@cache
def unrestricted(mass, cap):
    if mass == 0:
        return 1
    if mass < 2 or cap < 2:
        return 0
    cap = min(mass, cap)
    return unrestricted(mass, cap - 1) + unrestricted(mass - cap, cap)


@cache
def budget_count(mass, cap, budget):
    """Split on the multiplicity of the maximum allowed part."""
    if budget < mass // 2 or mass == 1:
        return 0
    if mass == 0:
        return 1
    cap = min(cap, mass)
    if cap < 2:
        return 0
    if budget >= multiplicity_limit(mass, cap):
        return unrestricted(mass, cap)
    cost = comb(cap, 2)
    return sum(budget_count(mass - k * cap, cap - 1, budget - k * cost)
               for k in range(min(mass // cap, budget // cost) + 1))


def interval_partitions(mass, cap, lower, upper):
    """List partitions of mass whose missing-edge cost is in [lower, upper]."""
    if mass == 0:
        if lower <= 0 <= upper:
            yield ()
        return
    if mass == 1 or upper < mass // 2 or lower > multiplicity_limit(mass, cap):
        return
    for size in range(min(mass, cap), 1, -1):
        cost = comb(size, 2)
        if cost <= upper:
            for tail in interval_partitions(mass - size, size, lower - cost, upper - cost):
                yield (size,) + tail


def pair_failure(total, m):
    return triangle(max(0, total - m)) > total


def pair_obstructions(n, d):
    """Recover all failing pairs by first choosing the mass outside the top pair."""
    m = n - d - 1
    for rest in range(min(d, n - 3)):
        total = n - rest
        if not pair_failure(total, m):
            continue
        for b in range(max(2, total - m), total // 2 + 1):
            a = total - b
            room = triangle(m) - comb(a, 2) - comb(b, 2)
            for tail in interval_partitions(rest, b, 0, room):
                yield (a, b) + tail


def failures(parts, m):
    """Return explicit deficiencies forced by pairs, triples and the star."""
    def overlap(i, j):
        return triangle(max(0, parts[i] + parts[j] - m))

    ids = range(len(parts))
    bonds = {(i, j): overlap(i, j) for i, j in combinations(ids, 2)}
    pair = max((w - parts[i] - parts[j] for (i, j), w in bonds.items()), default=0)
    triple = 0
    for i, j, k in combinations(ids, 3):
        size = parts[i] + parts[j] + parts[k]
        triple = max(triple, bonds[i, j] + bonds[i, k] + bonds[j, k]
                     - triangle(max(0, size - 2 * m)) - size)
    star = sum(max(0, bonds[0, j] - parts[j]) for j in ids[1:]) - parts[0]
    return max(pair, triple, star, 0)


def check_quadratic(vanishes, variables):
    """Zero testing for degree at most two via finite differences on a basis."""
    origin = (0,) * variables
    axes = [tuple(int(i == j) for j in range(variables)) for i in range(variables)]
    probes = [origin] + axes + [tuple(2 * t for t in axis) for axis in axes]
    probes += [tuple(a + b for a, b in zip(u, v)) for u, v in combinations(axes, 2)]
    demand(all(vanishes(*p) == 0 for p in probes), "polynomial coefficients")


def theorem_algebra():
    # Twice the overlap identity, so polynomial evaluation also accepts negatives.
    def overlap_residual(x, y, t, h):
        ell = x + y - t + h
        mixed = 2 * (ell - x) * (ell - y) - h * (h - 1)
        return (ell * (ell + 1) - mixed - x * (x + 1) - y * (y + 1)
                + t * (t + 1) - 2 * h * t)

    check_quadratic(overlap_residual, 4)

    # If t>0, use the nonnegative deficits A=m-a, B=m-b, C=m-c.
    # The displayed affine forms certify the signs before removing clamps.
    A, B, C, t = [tuple(int(i == j) for j in range(4)) for i in range(4)]
    ambient = tuple(sum(v) for v in zip(A, B, C, t))
    a, b, c = [tuple(m - u for m, u in zip(ambient, deficit)) for deficit in (A, B, C)]
    ab, ac, bc = [tuple(x + y - m for x, y, m in zip(u, v, ambient))
                  for u, v in ((a, b), (a, c), (b, c))]
    demand(all(min(form) >= 0 and form[-1] == 1 for form in (ab, ac, bc)),
           "positive triple branch")
    demand(tuple(l - x - y + z for l, x, y, z in zip(c, ac, bc, t)) == (0,) * 4,
           "h vanishes in the positive triple branch")

    def family_surplus(j):
        m = 9 * j
        return (m * (m + 1) - (m - 1) * (m - 2) - 30 * j) - 2 * (3 * j - 1)

    check_quadratic(family_surplus, 1)
    check_quadratic(lambda j: (triangle(5) - 6) * j - (9 * j - 1) - 1, 1)


MODULUS = 257


def inverse_table():
    demand(all(MODULUS % k for k in range(2, isqrt(MODULUS) + 1)), "field prime")
    return tuple([0] + [pow(k, -1, MODULUS) for k in range(1, MODULUS)])


def column_rank(matrix, width, inverse):
    """Column elimination on the transpose of the equation matrix."""
    rank = 0
    for col in range(width):
        selected = next((j for j in range(rank, len(matrix)) if matrix[j][col]), None)
        if selected is None:
            continue
        matrix[rank], matrix[selected] = matrix[selected], matrix[rank]
        pivot = matrix[rank]
        reciprocal = inverse[pivot[col]]
        for j in range(rank + 1, len(matrix)):
            other = matrix[j]
            coefficient = other[col] * reciprocal % MODULUS
            if coefficient:
                other[col:] = [(x - coefficient * y) % MODULUS
                               for x, y in zip(other[col:], pivot[col:])]
        rank += 1
        if rank == len(matrix):
            break
    return rank


def stress_rank(parts, m, inverse, attempt):
    # Put the first part on coordinate axes. Its independent equations are
    # deleted by taking the quotient before forming the remaining transpose.
    frame = parts[0]
    columns = [(i, j) for j in range(m) for i in range(j + 1) if i == j or j >= frame]
    seed = str((parts, m, attempt)).encode()
    state = int.from_bytes(sha256(seed).digest()[:4], "little")

    def coordinates():
        nonlocal state
        vector = []
        for _ in range(m):
            state ^= (state << 13) & 0xffffffff
            state ^= state >> 17
            state ^= (state << 5) & 0xffffffff
            vector.append(state % MODULUS)
        return vector

    residual = []
    for size in parts[1:]:
        vectors = [coordinates() for _ in range(size)]
        for u, v in combinations(vectors, 2):
            residual.append([(u[i] * v[j] + u[j] * v[i] * (i != j)) % MODULUS
                             for i, j in columns])
    return comb(frame, 2) + column_rank(residual, len(columns), inverse)


def prove_rank(parts, m, target, field):
    for attempt in range(4):
        if stress_rank(parts, m, field, attempt) >= target:
            return
    raise OracleFailure(f"no rank witness for {parts}, m={m}, target={target}")


def insert_at_top(predecessor):
    """Inverse of deleting a vertex in the largest part, for parts >= 3."""
    if not predecessor:
        return
    a = predecessor[0]
    yield (a + 1,) + predecessor[1:]
    if a >= 3 and a - 1 in predecessor:
        i = predecessor.index(a - 1)
        yield (a,) + predecessor[:i] + predecessor[i + 1:]


def frontier(n, d, previous_bad):
    """Maxwell boundary, inverse deletion of known failures, and the all-twos case."""
    m = n - d - 1
    budget = triangle(m)
    if n % 2 == 0:
        yield (2,) * (n // 2)
    for a in range(3, m + 1):
        lower = 0 if n == d + 2 else triangle(m - 1) + a
        for tail in interval_partitions(n - a, a, lower - comb(a, 2),
                                        budget - comb(a, 2)):
            yield (a,) + tail
    for predecessor in previous_bad:
        for parts in insert_at_top(predecessor):
            if missing(parts) <= budget:
                yield parts


def classify(field):
    prior = {}
    for d in range(2, 17):
        threshold = max(7, comb(d + 2, 2))
        # Any collection of parts of size <= d reaches d+1 by size 2d.
        # Thus the complementary side still has at least d+1 vertices.
        demand(threshold >= 3 * d + 1, f"large-graph merge threshold d={d}")
        pair_total = window = witnesses = 0
        extras = set()
        bad = prior[d] = {}
        for n in range(d + 2, threshold):
            m = n - d - 1
            window += budget_count(n, m, triangle(m))
            pairs = set(pair_obstructions(n, d))
            pair_total += len(pairs)
            bad[n] = set(pairs)
            candidates = {t for t in frontier(n, d, bad.get(n - 1, ()))
                          if missing(t) <= triangle(m)} - pairs
            proved = set()

            def earlier(parts, dim):
                order = sum(parts)
                if dim == 1:
                    return len(parts) > 1 or order <= 1
                if order <= dim + 1:
                    return missing(parts) == 0
                if missing(parts) > triangle(order - dim - 1):
                    return False
                if dim == d and order == n:
                    return parts not in bad[n] and (parts not in candidates or parts in proved)
                return parts not in prior[dim].get(order, ())

            for parts in sorted(candidates, key=lambda t: (len(t), t)):
                if failures(parts, m):
                    extras.add(parts)
                    bad[n].add(parts)
                    continue
                if len(parts) <= 3:
                    proved.add(parts)
                    continue
                rigid = False
                for i, a in enumerate(parts):
                    remainder = parts[:i] + parts[i + 1:]
                    deletion = (tuple(sorted(remainder + (a - 1,), reverse=True))
                                if a > 2 else remainder)
                    if earlier(deletion, d - (a == 2)):
                        rigid = True
                        break
                if not rigid:
                    for i, j in combinations(range(len(parts)), 2):
                        merge = tuple(sorted(
                            [p for k, p in enumerate(parts) if k not in (i, j)]
                            + [parts[i] + parts[j]], reverse=True))
                        if earlier(merge, d):
                            rigid = True
                            break
                if not rigid:
                    prove_rank(parts, m, missing(parts), field)
                    witnesses += 1
                proved.add(parts)
        digest = sha256(repr(sorted(extras)).encode()).hexdigest()
        print(f"ORACLE {d} {window} {pair_total} {len(extras)} {digest} {witnesses}")


def main():
    if sys.argv[1:]:
        print("usage: python3 independent_oracle.py", file=sys.stderr)
        return 2
    try:
        theorem_algebra()
        field = inverse_table()
        for parts, d in (((10, 6, 4), 8), ((12, 6, 5), 9), ((17, 7, 4, 4), 13),
                         ((17, 8, 6, 5), 16), ((26, 6, 6, 6), 16)):
            m = sum(parts) - d - 1
            lower = failures(parts, m)
            demand(lower > 0, f"boundary lower bound {parts}")
            prove_rank(parts, m, missing(parts) - lower, field)
            print(f"BOUNDARY {d} {parts} deficiency={lower}")
        classify(field)
    except OracleFailure as exc:
        print(f"ORACLE FAIL: {exc}", file=sys.stderr)
        return 1
    print("ORACLE PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
