"""Independent ternary verifier by alternating extensions and layer propagation."""
import functools
import hashlib
import math

BOUND = 63


def divisor(power):
    return 32 if power == 15 else 12


def quadratic(n):
    return math.comb(n + 1, 2)


def ordered_bases():
    sizes = [1]
    for dimension in range(1, BOUND + 3):
        column = (1 << dimension) - 1
        sizes.append((sizes[-1] << (dimension - 1)) * column)
    return sizes


LINEAR = ordered_bases()


@functools.cache
def subspaces(dim, rank, field_bits=1):
    # Count incidences with a projective point, cancelling the field factor.
    if not 0 <= rank <= dim:
        return 0
    if rank == 0 or rank == dim:
        return 1
    reduced = subspaces(dim - 1, rank - 1, field_bits)
    incidence = (reduced << (field_bits * dim)) - reduced
    number, rest = divmod(incidence, (1 << (field_bits * rank)) - 1)
    if rest:
        raise ArithmeticError("nonintegral projective quotient")
    return number


def form_table():
    # Extend the alternating matrix by one row and column. The rank
    # increases by two precisely off the old image.
    records = {}
    polar = [1]
    for n in range(1, BOUND + 1):
        next_row = [0] * (1 + n // 2)
        for j, count in enumerate(polar):
            same = count << (j + j)
            next_row[j] += same
            rest = (count << (n - 1)) - same
            if rest:
                next_row[j + 1] += rest
        polar = next_row
        if sum(polar) != 1 << math.comb(n, 2):
            raise ArithmeticError("alternating rank distribution")
        # The refinements of a symplectic plane have Arf counts (3,1).
        even, odd = 1, 0
        buckets = []
        for h, forms in enumerate(polar):
            radial = (1 << n) - even - odd
            if radial:
                buckets.append(forms * radial)
            if h:
                buckets += [forms * even, forms * odd]
            even, odd = 3 * even + odd, even + 3 * odd
        if sum(buckets) != (1 << quadratic(n)) - 1:
            raise ArithmeticError("quadratic orbit partition")
        records[n] = tuple(buckets)
    return records


ORBIT = form_table()


def multiplier(rank, width):
    return min(math.comb(width, 2), width * min(width, rank) * 2 // 3)


def extension_rows(rank):
    # Row w stores the number of lifts per fixed t-plane at position t.
    rows = [[1]]
    group_caps = [1]
    cap_data = {1: 1, 2: 2, 3: 5, 4: 14, 5: 51, 6: 267, 7: 2328, 8: 56092, 9: 10494213}
    forms = quadratic(rank)
    for prior in range(BOUND - rank):
        stage = prior + 1
        entries = [0]
        for t in range(1, len(rows[prior])):
            free = t + multiplier(rank, t) + (prior - t) * min(rank, t)
            count = rows[prior][t]
            entries.append(((count << free) - count) << (forms - t))
        if stage <= forms:
            entries.append(1)
        rows.append(entries)
        if rank == 1:
            group_caps.append(1)
            continue
        exponent = forms + min(rank * prior, math.comb(prior, 2))
        limit = (group_caps[prior] << exponent) - group_caps[prior]
        if rank + stage in cap_data:
            limit = min(limit, cap_data[rank + stage])
        if rank == 7 and stage == 2:
            limit = 1139
        by_plane = sum(subspaces(forms - 1, j - 1) * entries[j] for j in range(1, len(entries)))
        group_caps.append(min(limit, len(ORBIT[rank]) * by_plane))
    return rows, group_caps


def strict_index(rank, mass, budget):
    # Rewrite the strict tests in 1/I. Each lower bound is
    # (mass / budget) / 2^(k-1) - 1/|GL(k,2)|. Take their maximum.
    full = LINEAR[rank]
    if not mass or mass * full < budget:
        return full
    top, bottom = mass, budget << rank
    for k in range(rank, 0, -1):
        scale = budget << (k - 1)
        excess = mass * LINEAR[k] - scale
        if excess <= 0:
            break
        den = scale * LINEAR[k]
        if excess * bottom > top * den:
            top, bottom = excess, den
    return min(full, (bottom - 1) // top)


def signs(rank, index):
    best = 1 << rank
    for k in range(1, rank + 1):
        size = LINEAR[k]
        score = ((index + size) << (k - 1)) // size
        best = min(score, best)
    return best


def filtered_planes(rank, t, index):
    if t == 0:
        return 1
    dim = 1 << t
    used, kinds = 1, 0
    for bucket in ORBIT[rank]:
        if bucket <= index * (dim - 1):
            used += bucket
            kinds += 1
    if used < dim:
        return 0
    # Accumulate a rational count of flags in reverse, cancelling by gcd.
    numerator, denominator = kinds, 1
    for k in reversed(range(1, t)):
        numerator *= used - (1 << k)
        denominator *= dim - (1 << k)
        common = math.gcd(numerator, denominator)
        numerator //= common
        denominator //= common
    return numerator // denominator


def endpoint_share(n, rank):
    quotient, remainder = divmod(subspaces(quadratic(rank), n - rank), LINEAR[rank])
    return quotient + int(remainder != 0)


def normal_charges():
    charges = [0] * (BOUND + 1)
    for rank in range(1, BOUND + 1):
        rows, caps = extension_rows(rank)
        forms = quadratic(rank)
        # Insert one earlier layer dimension at a time. The first row
        # counts all t-planes by itself.
        inherited = [subspaces(forms, j) for j in range(min(forms, BOUND-rank) + 1)]
        for i in range(1, min(len(inherited), max(2, 10 - rank))):
            for t in range(i, len(inherited)):
                candidate = caps[i] * subspaces(forms - i, t - i)
                inherited[t] = min(inherited[t], candidate)
        for depth, row in enumerate(rows):
            exponent = rank + depth
            if exponent < 11:
                continue
            scale = divisor(exponent)
            full_cost = min(caps[depth], sum(inherited[j] * count for j, count in enumerate(row))) << rank
            unpaid = 0
            allowance = scale * LINEAR[rank] * subspaces(depth + 2, 2)
            for t in reversed(range(len(row))):
                if not row[t]:
                    continue
                idx = strict_index(rank, subspaces(forms - t, 2), allowance)
                if idx == 0:
                    continue
                weight = row[t] * signs(rank, idx)
                unpaid += weight * min(inherited[t], filtered_planes(rank, t, idx))
            weighted = endpoint_share(exponent + 2, rank) + scale * min(caps[depth] << rank, unpaid)
            charges[exponent] += min(weighted, scale * full_cost)
    return charges


def propagate():
    # Accumulate by absolute exponent, with the root plane count in
    # the initial state. A simple layer advances by either one or two.
    counts = [0] * (BOUND + 2)
    for active in range(1, BOUND // 2 + 1):
        for passive in range(BOUND - 2 * active + 1):
            rank = passive + 2 * active
            scalar = quadratic(passive) + active ** 2
            paired = active * passive + quadratic(active)
            limit = BOUND - rank
            totals = [0] * (limit + 1)
            for pairs in range(min(paired, limit // 2) + 1):
                moves = subspaces(paired, pairs, 2)
                for unpaired in range(min(scalar, limit - 2 * pairs) + 1):
                    t = unpaired + 2 * pairs
                    initial = moves * subspaces(scalar, unpaired)
                    if not t:
                        totals[0] += initial
                        continue
                    state = [0] * (limit + 1)
                    state[t] = initial
                    excess = t + multiplier(rank, t)
                    pitch = min(t, rank)
                    for position in range(t, limit + 1):
                        paths = state[position]
                        totals[position] += paths
                        if position < limit:
                            state[position + 1] += paths << (scalar - unpaired + excess)
                        if position + 1 < limit:
                            bits = 2 * (paired - pairs) + excess - excess % 2
                            state[position + 2] += paths << bits
                        excess += pitch
            jordan = 1 + passive // 2
            for position, n in enumerate(totals):
                e = position + rank
                counts[e] += n
                counts[e + 1] += (jordan * n) << (e + position * max(passive, active))
    return counts


def check():
    weighed = normal_charges()
    absolute = propagate()
    for power in range(11, BOUND + 1):
        total = weighed[power] + divisor(power) * absolute[power]
        denominator = divisor(power) * sum(endpoint_share(power + 2, r) for r in range(power + 2, 0, -1))
        if total <= 0 or total * 11 > denominator or (power == 15 and total * 1000 > 54 * denominator):
            raise ArithmeticError(("ternary comparison", power))
        digest = hashlib.sha256()
        digest.update(f"{total:#x}{denominator:#x}".encode("utf-8"))
        ppb, remainder = divmod(total * 1_000_000_000, denominator)
        print(power, ppb + bool(remainder), digest.hexdigest())


if __name__ == "__main__":
    check()
