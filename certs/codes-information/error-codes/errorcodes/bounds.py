"""Exact cardinality bounds and independently checkable LP witnesses."""

from fractions import Fraction
from math import comb, gcd

from .common import krawtchouk, require


def griesmer(q: int, k: int, d: int) -> int:
    return sum((d + q**i - 1) // q**i for i in range(k))


def elementary(q: int, n: int, k: int, d: int) -> tuple[int, Fraction, Fraction, int, int]:
    singleton = q**(n - d + 1)
    volume = sum(comb(n, i) * (q - 1)**i for i in range((d - 1) // 2 + 1))
    hamming = Fraction(q**n, volume)
    gap = q * d - (q - 1) * n
    plotkin = Fraction(q * d, gap) if gap > 0 else Fraction(0)
    dimension = max(i for i in range(n + 1) if griesmer(q, i, d) <= n)
    return singleton, hamming, plotkin, griesmer(q, k, d), dimension


def _summary(q: int, n: int, k: int, d: int, lp: Fraction) -> list[int]:
    s, h, p, g, m = elementary(q, n, k, d)
    strict = int(lp < min(s, h, q**m))
    return [s, h.numerator, h.denominator, p.numerator, p.denominator,
            g, m, lp.numerator, lp.denominator, strict]


def generate(q: int, n: int, k: int, d: int) -> list[int]:
    from .simplex import solve

    primal, dual = solve(q, n, d)
    lp = Fraction(sum(primal), primal[0])
    return [q, n, k, d, *_summary(q, n, k, d, lp), *primal, *dual]


def verify(data: list[int], purpose: str) -> Fraction:
    """Check the two sides of LP strong duality without trusting the solver."""
    q, n, k, d = data[:4]
    require(len(data) == 14 + 2 * (n + 1), "LP record length")
    primal, dual = data[14:15 + n], data[15 + n:]
    for vector in (primal, dual):
        require(vector[0] > 0 and gcd(*vector) == 1, "primitive scaling")
        require(all(0 <= x <= 10**9 for x in vector), "LP coordinates")
    require(not any(primal[1:d]), "forbidden distance")
    for i in range(1, n + 1):
        moment = sum(x * krawtchouk(i, j, n, q) for j, x in enumerate(primal))
        require(moment >= 0, "negative primal moment")

    def alpha(j: int) -> int:
        return sum(a * krawtchouk(i, j, n, q) for i, a in enumerate(dual))

    require(all(alpha(j) <= 0 for j in range(d, n + 1)), "dual sign")
    lp = Fraction(alpha(0), dual[0])
    require(lp == Fraction(sum(primal), primal[0]), "LP duality gap")
    require(_summary(q, n, k, d, lp) == data[4:14], "bound values")
    s, h, p, g, cap = elementary(q, n, k, d)
    if purpose == "attained":
        require(q**k == lp <= min(s, h) and (not p or lp <= p), "optimal size")
        require(g <= n and k <= cap, "linear dimension")
    elif purpose == "both":
        require(g > n and lp < q**k, "two refutations")
    elif purpose == "strict":
        require(data[13] == 1 and lp < q**k, "strict improvement")
    else:
        require(purpose == "boundary" and lp == q**k and g == n, "boundary equality")
    return lp


def residual(data: list[int]) -> None:
    """Binary minimum-word residual. The second Griesmer test forces exact d."""
    require(len(data) >= 10, "residual length")
    q, n, k, d, g, next_g = data[:6]
    require(q == 2 and g == griesmer(q, k, d) <= n, "binary Griesmer length")
    require(next_g == griesmer(q, k, d + 1) > n, "distance forced")
    require(data[6:10] == [q, n - d, k - 1, (d + 1) // 2], "residual parameters")
    require(verify(data[6:], "strict") < q**(k - 1), "residual contradiction")


def quantum_impossible(data: list[int]) -> None:
    require(len(data) == 5, "quantum refutation length")
    n, k, d, redundancy, required = data
    require(redundancy == n - k and required == 2 * (d - 1), "Singleton operands")
    require(redundancy < required, "no Singleton violation")
