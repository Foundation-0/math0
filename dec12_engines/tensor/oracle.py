"""Exact cut certificates for products of shared indices, with identity witnesses."""

import argparse
from fractions import Fraction as Q
from math import ceil, isqrt


def _log_interval(x, bits):
    """Enclose log2(1+sqrt(x)) with outward-rounded fixed-point squaring."""
    root = isqrt(x.numerator // x.denominator)
    prefix = (root + 1).bit_length() - 1
    if root * root == x and root + 1 == 1 << prefix:
        return Q(prefix), Q(prefix)
    unit = 1 << (2 * bits)
    low = (unit + isqrt((unit * unit * x.numerator) // x.denominator)) >> prefix
    high = low + 1
    scale = 1
    for _ in range(bits):
        low = low * low // unit
        high = -(-high * high // unit)
        if low < 2 * unit <= high:
            break
        carry = low >= 2 * unit
        if carry:
            low //= 2
            high = (high + 1) // 2
        prefix = 2 * prefix + int(carry)
        scale *= 2
    return Q(prefix, scale), Q(prefix + 1, scale)


def _validate(r, b, q):
    if any(type(v) is not int for v in (r, b, q)) or r < 1 or b < 0 or q < 1:
        raise ValueError("need integral r >= 1, b >= 0 and q >= 1")


def lower_rank(r, b, q, error2):
    """Theorem 2.1 rounded up, strengthened to at least one. Input is ε²."""
    _validate(r, b, q)
    if not isinstance(error2, (int, Q)) or not 0 <= error2 < 1:
        raise ValueError("need rational squared relative error in [0,1)")
    u = 1 - Q(error2)
    bits = 32
    while True:
        lo, hi = _log_interval((1 - u) / u, bits)
        low = max(1, ceil(u * r * (q - hi) / (q + b)))
        high = max(1, ceil(u * r * (q - lo) / (q + b)))
        if low == high:
            return low
        # A rational log would give (1+sqrt(x))^n = 2^m. For nonsquare
        # rational x its conjugate has smaller modulus, an impossibility.
        # For square x the only rational cases are handled above.
        bits *= 2


def witness(r, b, q, keep=None):
    """Materialize Z,G,E for I_r in exact arithmetic. Optionally drop a tail."""
    _validate(r, b, q)
    keep = r if keep is None else keep
    if type(keep) is not int or not 1 <= keep <= r:
        raise ValueError("keep must lie in [1,r]")
    size = b // q + 1
    z = [[Q(0)] * r for _ in range(r)]
    g = [[Q(0)] * r for _ in range(r)]
    e = [[Q(int(i == j)) for j in range(r)] for i in range(r)]
    for i in range(keep):
        start = i // size * size
        for j in range(start, min(start + size, keep)):
            z[i][j] = Q(2) ** (q * (i - j))
            if i > j:
                g[i][j] = -z[i][j]
            e[i][j] -= z[i][j] + g[i][j]
    return z, g, e


def frontier(r, q, error2, max_b):
    """Emit changes in lower and achievable ranks as fractional bits increase."""
    _validate(r, max_b, q)
    previous = None
    best, size, keep, achieved = r, 1, r, Q(0)
    for b in range(max_b + 1):
        lower = lower_rank(r, b, q, error2)
        width = b // q + 1
        if b % q == 0 and 1 < width <= r:
            # The error of a full block is sum((width-d)*x**d, 1<=d<width).
            # Each retained diagonal costs less than deleting it. At a fixed
            # rank fill the blocks before testing a final partial block.
            x = Q(1, 1 << (2 * q))
            def block_cost(h):
                return x * (h - 1 - h * x + x ** h) / (1 - x) ** 2

            cost = block_cost(width)
            k = min((r - 1) // width + 1, ceil((1 - error2) * r / (width - cost)))
            n = min(r, k * width)
            whole, tail = divmod(n, width)
            error = whole * cost + block_cost(tail) + (r - n)
            if error <= error2 * r and k < best:
                best, size, keep, achieved = k, width, n, error / r
        elif b == 0:
            best = keep = ceil((1 - error2) * r)
            achieved = Q(r - keep, r)
        if previous != (lower, best):
            yield b, lower, best, (size - 1) * q, keep, achieved
            previous = lower, best


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("r", type=int)
    parser.add_argument("q", type=int)
    parser.add_argument("epsilon", type=Q)
    parser.add_argument("max_b", type=int)
    args = parser.parse_args()
    if not 0 <= args.epsilon < 1:
        parser.error("epsilon must lie in [0,1)")
    print("b lower_rank witness_rank witness_b keep relative_error_squared")
    for row in frontier(args.r, args.q, args.epsilon ** 2, args.max_b):
        print(*row)
