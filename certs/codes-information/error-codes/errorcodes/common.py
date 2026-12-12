"""Common integer identities used by the Python verifier."""

from functools import lru_cache
from math import comb


def require(condition: bool, reason: str) -> None:
    if not condition:
        raise ValueError(reason)


@lru_cache(maxsize=4096)
def krawtchouk(k: int, x: int, n: int, q: int) -> int:
    """K_k(x), the coefficient of z^k in (1-z)^x (1+(q-1)z)^(n-x)."""
    return sum(
        (-1)**j * (q - 1)**(k - j) * comb(x, j) * comb(n - x, k - j)
        for j in range(max(0, k + x - n), min(x, k) + 1)
    )


def macwilliams(A: list[int], q: int) -> list[int]:
    """Compute every dual coefficient, including zeros, with exact division."""
    n = len(A) - 1
    total = sum(A)
    require(total > 0, "empty enumerator")
    result = []
    for i in range(n + 1):
        scaled = sum(a * krawtchouk(i, j, n, q) for j, a in enumerate(A))
        value, remainder = divmod(scaled, total)
        require(remainder == 0 and value >= 0, "invalid transformed coefficient")
        result.append(value)
    return result
