# SPDX-License-Identifier: Apache-2.0
"""Construct signed reciprocal sums from their first digits at the primes."""

from math import isqrt, prod


def _powers(n):
    """Map each prime p <= n to its largest power q <= n."""
    composite = bytearray(n + 1)
    for p in range(2, isqrt(n) + 1):
        if not composite[p]:
            composite[p * p::p] = b"\x01" * (n // p - p + 1)
    powers = {}
    for p in range(2, n + 1):
        if not composite[p]:
            q = p
            while q * p <= n:
                q *= p
            powers[p] = q
    return powers


def _finish(powers, scale, residual, signs, *, first_digits_fixed):
    """Repair odd prime digits, then write the exact remainder in base two."""
    limit = len(signs) - 1
    for p in reversed(powers):
        if p == 2:
            break
        q = powers[p]
        r = q // p if first_digits_fixed else q
        while r > 1:
            digit, rem = divmod(residual, q // r)
            if rem:
                raise AssertionError("lost a higher prime digit")
            digit %= p
            if digit:
                # Choose the larger of j and p-j, compensating with the sign.
                bound = limit // r if first_digits_fixed else isqrt(limit)
                shift = 1 << ((bound // (p - 1)).bit_length() - 1)
                j = (scale // q) * pow(digit * shift, -1, p) % p
                sign = 1
                if 2 * j < p:
                    j, sign = p - j, -1
                t = r * shift * j
                if signs[t] or scale % t:
                    raise AssertionError("invalid repair denominator")
                signs[t] = sign
                residual -= sign * (scale // t)
            r //= p

    dyadic = powers[2] // 2 if first_digits_fixed else powers[2]
    units, rem = divmod(abs(residual), scale // dyadic)
    if rem or units >= 2 * dyadic:
        raise AssertionError("remainder outside dyadic range")
    for bit in range(units.bit_length()):
        if units & (1 << bit):
            t = dyadic >> bit
            if signs[t]:
                raise AssertionError("dyadic denominator already used")
            signs[t] = 1 if residual > 0 else -1
    return tuple(signs[1:])


def smooth(y, u):
    """For integral u, y >= 2 and |2u| <= L_y return signs on 1..y² summing to u/L_y.

    Every denominator used divides L_y. The larger index range allows the
    multiplier for each odd prime to be chosen in the upper half of its field.
    """
    if y < 2:
        raise ValueError("expected y >= 2")
    powers = _powers(y)
    scale = prod(powers.values())
    if 2 * abs(u) > scale:
        raise ValueError("target outside the half-unit interval")
    return _finish(powers, scale, u, [0] * (y * y + 1), first_digits_fixed=False)


def _top(p, k, target):
    """Return signed indices for a sum of inverses equal to target modulo p."""
    if target == 0:
        return ()
    y = 1 + (p - 1).bit_length()
    if k >= y * y:
        scale = prod(_powers(y).values())
        u = target * scale % p
        if 2 * u > p:
            u -= p
        return tuple(j * s for j, s in enumerate(smooth(y, u), 1) if s)

    # Each predecessor was reached before j, so no index can be used twice.
    paths = {0: None}
    for j in range(1, k + 1):
        inv = pow(j, -1, p)
        for previous in tuple(paths):
            for s in (1, -1):
                residue = (previous + s * inv) % p
                if residue not in paths:
                    paths[residue] = (previous, s * j)
        if target in paths:
            terms = []
            while target:
                target, index = paths[target]
                terms.append(index)
            return tuple(terms)
    return None


def signed(n, u):
    """For integral u, return signs on 1..n giving u/L_n, or None if no such signs exist.

    Raise ValueError unless n >= 1 and |u/L_n| <= 2H_floor(sqrt(n)) - H_n.
    """
    if n < 1:
        raise ValueError("expected n >= 1")
    if n == 1:
        if abs(u) > 1:
            raise ValueError("target outside the central interval")
        return (u,)

    m = isqrt(n)
    powers = _powers(n)
    scale = prod(powers.values())
    if 6 * abs(u) > scale:
        radius = sum(scale // j for j in range(1, m + 1))
        radius -= sum(scale // j for j in range(m + 1, n + 1))
        if abs(u) > radius:
            raise ValueError("target outside the central interval")

    signs = [0] * (n + 1)
    residual = u
    for p in reversed(powers):
        q = powers[p]
        target = u * pow(scale // q, -1, p) % p
        terms = _top(p, n // q, target)
        if terms is None:
            return None
        for index in terms:
            t = abs(index) * q
            signs[t] = 1 if index > 0 else -1
            residual -= signs[t] * (scale // t)

    # Spend the small non-dyadic denominators until we cross the target.
    direction = 1 if residual > 0 else -1
    for j in range(3, m + 1):
        if direction * residual <= 0:
            break
        if j & (j - 1):
            signs[j] = direction
            residual -= direction * (scale // j)
    return _finish(powers, scale, residual, signs, first_digits_fixed=True)
