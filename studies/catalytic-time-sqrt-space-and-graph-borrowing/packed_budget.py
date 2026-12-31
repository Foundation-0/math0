"""Binary tree budgets with a single integer controller.

The stack stores r-ary return frames. All stacks of length i<h have A
possible local states per stack. At i=h the node must be a leaf, with
entry and exit only. One global halt follows all stack codes. These are
reserved ranges, including syntactically valid but unreachable codes.
Arithmetic and the address decoder are combinational in this model.
"""
import json
from math import isqrt


def _positive(*numbers):
    if any(type(x) is not int or x < 1 for x in numbers):
        raise ValueError("expected positive integers")


def dimensions(b, d, h, N):
    """Return (frame radix, nonterminal local capacity, total control states)."""
    _positive(b, d, N)
    if type(h) is not int or h < 0:
        raise ValueError("expected nonnegative height")
    r = 2 * d * N
    A = r + (N << (d * b)) + 1
    leaves = r ** h
    states = A * ((leaves - 1) // (r - 1)) + 2 * leaves + 1
    return r, A, states


def control_states(b, d, h, N):
    return dimensions(b, d, h, N)[2]


def _shape(b, d, chunk, limbs):
    _positive(b, d, chunk)
    if chunk > b:
        raise ValueError("chunk too wide")
    if limbs is not None:
        _positive(limbs)
        if limbs > b:
            raise ValueError("too many groups")
        u, extra = divmod(b, limbs)
        return limbs, 1 + d * (((limbs + extra) << u) - limbs)
    full, rem = divmod(b, chunk)
    return full + int(rem > 0), 1 + d * (full * ((1 << chunk) - 1) + (1 << rem) - 1)


def space(b, d, h, chunk=1, *, limbs=None):
    """Tree bits, including borrowed blocks, target and integer controller."""
    m, N = _shape(b, d, chunk, limbs)
    return (d + 1) * m * N.bit_length() + (control_states(b, d, h, N) - 1).bit_length()


def block_space(t, k, chunk=1, *, limbs=None):
    """Two-tape registered bits, including the candidate history."""
    _positive(t, k)
    if k > t:
        raise ValueError("block larger than duration")
    B = (t + k - 1) // k
    return B + space(2 * k + 1, 2, B - 1, chunk, limbs=limbs)


def _fixed_widths(b):
    # Within a constant group count, increasing the fixed width only raises
    # the sum of powers of two and hence cannot reduce the budget.
    c = 1
    while True:
        yield c
        count = (b - 1) // c
        if not count:
            return
        c = (b - 1) // count + 1


def optimum(t, balanced=False, aligned=False):
    """Minimize (bits, block width, chunk or group count).

    balanced=True permits arbitrary partitions, returning the group count.
    aligned=True requires exact divisibility, so no transitions are padded.
    """
    _positive(t)
    k0 = 1 if aligned else isqrt(t)
    best = (block_space(t, k0), k0, 2 * k0 + 1 if balanced else 1)
    for k in range(1, t + 1):
        b = 2 * k + 1
        if 3 * b + 3 > best[0]:
            break
        if aligned and t % k:
            continue
        B = (t + k - 1) // k
        # For B>=2, states-1 >= N * 2^(2b) * (4N)^(B-2)
        # with N>=2b+1. The output and two borrow blocks need >=3b bits.
        if B >= 2:
            q = (2 * b + 1).bit_length()
            if B + 5 * b + q + (B - 2) * (q + 1) > best[0]:
                continue
        for c in range(1, b + 1) if balanced else _fixed_widths(b):
            m, N = _shape(b, 2, 1 if balanced else c, c if balanced else None)
            q = N.bit_length()
            data = B + 3 * m * q
            lower = 2 if B == 1 else 2 * b + q + (B - 2) * (q + 1)
            if data + lower > best[0]:
                continue
            ctrl = (control_states(b, 2, B - 1, N) - 1).bit_length()
            best = min(best, (data + ctrl, k, c))
    return best


def crossover(balanced=False, aligned=False):
    """First duration with a strict win against one bit per requested step."""
    # The padded optimum F is monotone, as each existing price increases
    # weakly and a newly allowed one-block layout can trim its last bits.
    t = 1
    while True:
        bits, k, _ = optimum(t, balanced)
        if bits < t:
            break
        t = bits + 1
    if not aligned:
        return t
    # Exact multiples are a subset. The first padded winner still wins
    # at the far endpoint of its own interval, which is an exact multiple.
    for u in range(t, ((t + k - 1) // k) * k + 1):
        if optimum(u, balanced, True)[0] < u:
            return u
    raise ArithmeticError("missing aligned witness")


def _cover(balanced):
    # Downward intervals (F(u),u] are entirely winning. At the first failed
    # u, u+1 is the start of the contiguous strict winning suffix. A one-bit
    # plan covers every t>=16384 by the separate-field tail bound.
    u = 16384
    cover = [u]
    while True:
        cost = optimum(u, balanced)[0]
        if cost >= u:
            return cover
        cover.append(cost)
        u = cost


def _exhaustive():
    """Independent short interval scan via the recurrence T'=A+rT.

    Any earlier win needs 3b < 736, so k <= 122. For each k the last
    interval tested contains 736. All chunk choices are checked before
    pruning, with the two families using explicit lists of widths.
    """
    first = [None, None]
    aligned = [None, None]
    for k in range(1, 123):
        b = 2 * k + 1
        for c in range(1, b + 1):
            fixed = [min(c, b - i) for i in range(0, b, c)]
            balanced = [(b + i) // c for i in range(c)]
            for mode, widths in enumerate((fixed, balanced)):
                N = 1 + sum(2 * (2 ** u - 1) for u in widths)
                regs = 3 * len(widths) * N.bit_length()
                tree = 2
                for B in range(1, 2 + 735 // k):
                    price = B + regs + tree.bit_length()
                    if price < k * B:
                        t = max(price, k * (B - 1)) + 1
                        item = (t, price, k, c)
                        if first[mode] is None or item < first[mode]:
                            first[mode] = item
                        exact = (k * B, price, k, c)
                        if aligned[mode] is None or exact < aligned[mode]:
                            aligned[mode] = exact
                        break
                    tree = 1 + N * (4 + 2 ** (2 * b)) + 4 * N * tree
    return first, aligned


def demo():
    first, exact = _exhaustive()
    results = {}
    for i, name in enumerate(("fixed", "balanced")):
        family = {}
        for align, label, expected in ((False, "first", first[i]), (True, "aligned", exact[i])):
            t = crossover(bool(i), align)
            found = (t, *optimum(t, bool(i), align))
            if found != expected or found[:3] != ((736 if align else 734), 733, 23):
                raise ArithmeticError("interval discrepancy")
            family[label] = found
        cover = _cover(bool(i))
        family["cover"] = cover
        family["permanent"] = cover[-1] + 1
        family["at_10000"] = optimum(10000, bool(i))
        results[name] = family
    return results


if __name__ == "__main__":
    print(json.dumps(demo(), sort_keys=True, separators=(",", ":")))
