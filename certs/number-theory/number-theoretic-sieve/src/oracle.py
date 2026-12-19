"""Independent Euler sieve and deterministic inputs for the native checks."""

from array import array
from hashlib import shake_256
from math import isqrt
from struct import iter_unpack
from typing import NamedTuple

LIMIT = 1_000_000
CHECKPOINTS = (0, 1, 2, 10, 100, 1000, 10_000, 32_767, 32_768, 32_769, 100_000, LIMIT)
MAX64 = (1 << 64) - 1

# Includes prime divisors of composite test bases, hard composites and endpoints.
CHALLENGES = (
    0, 1, 2, 3, 4, 5, 13, 37, 73, 193, 407521, 299210837,
    561, 1105, 1729, 2465, 2821, 6601, 8911,
    2047, 1373653, 25326001, 3215031751, 2152302898747, 3474749660383,
    341550071728321, 3825123056546413051, 4294967291, (1 << 32) - 1,
    4294967291 ** 2, 4294967291 * 4294967279, (1 << 61) - 1,
    (1 << 63) - 1, 1 << 63, 18446743347860078593, 18446744069414584321,
    MAX64 - 58, MAX64 - 1, MAX64,
)


class Table(NamedTuple):
    bits: bytes
    mu: array
    phi: array
    pi: int
    mertens: int
    summatory: int


def sieve(n):
    """Compute each composite from its least prime factor exactly once."""
    if type(n) is not int or n < 0:
        raise ValueError("expected a nonnegative integer")
    bits = bytearray(n // 8 + 1)
    mu = array("b", [0]) * (n + 1)
    phi = array("I", [0]) * (n + 1)
    if n:
        mu[1] = phi[1] = 1
    primes = []
    for k in range(2, n + 1):
        if phi[k] == 0:
            primes.append(k)
            bits[k >> 3] |= 1 << (k & 7)
            mu[k] = -1
            phi[k] = k - 1
        for p in primes:
            product = p * k
            if product > n:
                break
            if k % p == 0:
                phi[product] = p * phi[k]
                break
            phi[product] = (p - 1) * phi[k]
            mu[product] = -mu[k]
    return Table(bytes(bits), mu, phi, len(primes), sum(mu), sum(phi))


def candidates():
    """Exercise all small residues, full-width words, and large odd squares."""
    words = shake_256(b"uint64 test vectors").digest(8192 * 8)
    return (*range(65536), *CHALLENGES, *(n for n, in iter_unpack("<Q", words)),
            *(k * k for k in range(isqrt(MAX64), isqrt(MAX64) - 1024, -2)))
