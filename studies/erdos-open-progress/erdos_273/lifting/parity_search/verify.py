"""Verify the saved partial placements on the one parity without modulus 4."""
from math import isqrt, lcm
from pathlib import Path

for n, expected in [(2520, 96), (7560, 148), (15120, 219), (30240, 324),
                    (83160, 766), (166320, 916), (332640, 1071)]:
    path = Path(__file__).with_name(f"{n}.txt")
    pairs = [tuple(map(int, line.split())) for line in path.read_text().splitlines()]
    pool = [q for q in range(3, n + 1) if n % q == 0 and
            all((2*q + 1) % p for p in range(2, isqrt(2*q + 1) + 1))]
    if [q for q, a in pairs] != pool or lcm(*pool) != n:
        raise ValueError(path)
    remaining = set(range(n))
    for q, a in pairs:
        if not 0 <= a < q:
            raise ValueError((path, q, a))
        remaining.difference_update(range(a, n, q))
    if len(remaining) != expected:
        raise ValueError((path, len(remaining)))
    print(n, len(pool), len(remaining), min(remaining))
