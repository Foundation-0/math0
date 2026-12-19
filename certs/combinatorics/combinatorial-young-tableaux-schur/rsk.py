"""Permutation RSK and exact disjoint-subsequence certificates."""

from bisect import bisect_right
from itertools import permutations, product


def insert(word):
    """Record each newly occupied cell at the time it is created."""
    p, q = [], []
    for time, x in enumerate(word, 1):
        for i, row in enumerate(p):
            j = bisect_right(row, x)
            if j == len(row):
                row.append(x)
                q[i].append(time)
                break
            x, row[j] = row[j], x
        else:
            p.append([x])
            q.append([time])
    return tuple(map(tuple, p)), tuple(map(tuple, q))


def reverse_bump(p, q):
    """Recover the word from two SYT using only corner removals and backward scans."""
    rows = list(map(list, p))
    times = list(map(list, q))
    word = []
    for t in range(sum(map(len, p)), 0, -1):
        for i, row in enumerate(times):
            if row and row[-1] == t:
                row.pop()
                break
        else:
            raise ValueError("missing corner")
        x = rows[i].pop()
        for r in range(i - 1, -1, -1):
            above = rows[r]
            for j in range(len(above) - 1, -1, -1):
                if above[j] < x:
                    x, above[j] = above[j], x
                    break
            else:
                raise ValueError("missing predecessor")
        word.append(x)
    return tuple(reversed(word))


def greene(word):
    """Maximize the number of positions covered by at most k increasing chains.

    cover[S] is a minimum chain partition of the position mask S. The chain
    containing its first position is either a singleton or continues with
    a single chain of larger entries. Try all such tails. Both the tail
    and its complement in the remaining positions are smaller masks.
    """
    n = len(word)
    successors = [sum(1 << j for j in range(i + 1, n) if word[j] > x)
                  for i, x in enumerate(word)]
    cover = [()]
    best = [0] * (n + 1)
    for mask in range(1, 1 << n):
        first = mask & -mask
        rest = mask ^ first
        chosen = (first,) + cover[rest]
        possible = rest & successors[first.bit_length() - 1]
        tail = possible
        while tail:
            if len(cover[tail]) == 1 and 1 + len(cover[rest ^ tail]) < len(chosen):
                chosen = (first | tail,) + cover[rest ^ tail]
            tail = (tail - 1) & possible
        cover.append(chosen)
        k = len(chosen)
        if mask.bit_count() > best[k].bit_count():
            best[k] = mask

    maxima, witnesses = [], []
    winner = 0
    for mask in best[1:]:
        if mask.bit_count() > winner.bit_count():
            winner = mask
            witnesses.append(cover[winner])
        maxima.append(winner.bit_count())
    return tuple(maxima), tuple(witnesses)


def check_profile(word, lengths, maxima, witnesses):
    """Check shape predictions and replay each family of disjoint position masks."""
    n = len(word)
    if maxima != tuple(sum(lengths[:k]) for k in range(1, n + 1)):
        raise ValueError("Greene discrepancy")
    # Once all n positions are covered the last family works for every larger budget.
    if len(witnesses) != len(lengths):
        raise ValueError("missing family")
    for k, chains in enumerate(witnesses, 1):
        if len(chains) != k:
            raise ValueError("chain budget")
        used = 0
        for mask in chains:
            if not 0 < mask < 1 << n or mask & used:
                raise ValueError("invalid or overlapping masks")
            values = [x for i, x in enumerate(word) if mask & (1 << i)]
            if any(a >= b for a, b in zip(values, values[1:])):
                raise ValueError("nonincreasing step")
            used |= mask
        if used.bit_count() != maxima[k - 1]:
            raise ValueError("wrong union size")


def check_extrema(word, lis, lds):
    """Independently extend the best subsequences ending at each earlier index."""
    up = [1] * len(word)
    down = [1] * len(word)
    for i, x in enumerate(word):
        for j in range(i):
            if word[j] < x:
                up[i] = max(up[i], up[j] + 1)
            elif word[j] > x:
                down[i] = max(down[i], down[j] + 1)
    if (max(up), max(down)) != (lis, lds):
        raise ValueError("LIS or LDS discrepancy")


def check_pair(word, inverse, pair, reflected, tableaux, seen):
    p, q = pair
    shape = tuple(map(len, p))
    if shape not in tableaux or p not in tableaux[shape] or q not in tableaux[shape]:
        raise ValueError("invalid tableau pair")
    if pair in seen:
        raise ValueError("collision")
    if reverse_bump(p, q) != word:
        raise ValueError("round trip")
    if (word == inverse) != (p == q):
        raise ValueError("involution discrepancy")
    if reflected != (q, p):
        raise ValueError("inversion symmetry")
    seen.add(pair)
    return shape


def check_image(seen, tableaux):
    expected = {pair for group in tableaux.values() for pair in product(group, repeat=2)}
    if seen != expected:
        raise ValueError("incomplete image")


def records(n, tableaux):
    """Exhaust S_n and compare its image with the full SYT pair set, diagonal included."""
    seen = set()
    letters = range(1, n + 1)
    for word in permutations(letters):
        inverse = tuple(word.index(x) + 1 for x in letters)
        pair = insert(word)
        shape = check_pair(word, inverse, pair, insert(inverse), tableaux, seen)
        columns = tuple(sum(r >= j for r in shape) for j in range(1, shape[0] + 1))
        negated = tuple(-x for x in word)
        inc, inc_masks = greene(word)
        dec, dec_masks = greene(negated)
        check_extrema(word, inc[0], dec[0])
        check_profile(word, shape, inc, inc_masks)
        check_profile(negated, columns, dec, dec_masks)
        yield dict(n=n, permutation=word, inverse=inverse, shape=shape, P=pair[0], Q=pair[1],
                   increasing=inc, decreasing=dec, inc_masks=inc_masks, dec_masks=dec_masks)
    check_image(seen, tableaux)


def mutations():
    """Require each injected fault to fail at the intended check."""
    word, inverse = (2, 3, 1), (3, 1, 2)
    p, q = ((1, 3), (2,)), ((1, 2), (3,))
    group = {(2, 1): {p, q}}
    profile = (word, (2, 1), (2, 3, 3))
    faults = [
        ("missing corner", reverse_bump, p, ((1, 3), (3,))),
        ("missing predecessor", reverse_bump, ((2, 3), (1,)), q),
        ("invalid tableau pair", check_pair, word, inverse, (p, ((1, 2, 3),)), (q, p), group, set()),
        ("collision", check_pair, word, inverse, (p, q), (q, p), group, {(p, q)}),
        ("round trip", check_pair, word, inverse, (q, p), (p, q), group, set()),
        ("involution discrepancy", check_pair, word, word, (p, q), (q, p), group, set()),
        ("inversion symmetry", check_pair, word, inverse, (p, q), (p, q), group, set()),
        ("incomplete image", check_image, {(p, q), (q, p)}, group),
        ("LIS or LDS discrepancy", check_extrema, word, 1, 2),
        ("LIS or LDS discrepancy", check_extrema, word, 2, 3),
        ("Greene discrepancy", check_profile, word, (2, 1), (2, 2, 3), ((3,), (3, 4))),
        ("missing family", check_profile, *profile, ((3,),)),
        ("chain budget", check_profile, *profile, ((3,), (3,))),
        ("invalid or overlapping masks", check_profile, *profile, ((3,), (3, 2))),
        ("nonincreasing step", check_profile, *profile, ((5,), (3, 4))),
        ("wrong union size", check_profile, *profile, ((1,), (3, 4))),
    ]
    for reason, test, *args in faults:
        try:
            test(*args)
        except ValueError as error:
            if str(error) != reason:
                raise
        else:
            raise ValueError(f"undetected RSK mutation: {reason}")
    return len(faults)
