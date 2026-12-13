"""Phase-free Pauli certificates. Site i occupies bits i (X) and n+i (Z)."""

from functools import lru_cache
from itertools import combinations
from math import comb

from .classical import binary_golay_checks
from .common import macwilliams, require


PARAMETERS = ((5, 1, 3), (7, 1, 3), (9, 1, 3), (15, 7, 3), (23, 1, 7))


def _swap(p, n):
    """Right multiplication by J, which converts the pairing to a dot product."""
    return (p >> n) | ((p & ((1 << n) - 1)) << n)


def _weight(p, n):
    return ((p | (p >> n)) & ((1 << n) - 1)).bit_count()


def _reduce(word, basis):
    while word:
        pivot = word.bit_length() - 1
        if pivot not in basis:
            break
        word ^= basis[pivot]
    return word


def _basis(rows):
    """Binary echelon form keyed by each row's highest nonzero bit."""
    result = {}
    for row in rows:
        row = _reduce(row, result)
        if row:
            result[row.bit_length() - 1] = row
    return result


def _kernel(equations, width):
    """Set each free bit in turn, solving from low to high pivot positions."""
    basis = _basis(equations)
    pivots = sorted(basis.items())
    for i in range(width):
        if i not in basis:
            word = 1 << i
            for pivot, row in pivots:
                if (word & row).bit_count() % 2:
                    word |= 1 << pivot
            yield word


def _span(rows):
    """Gray order changes just one coefficient at a time."""
    word = 0
    yield word
    for i in range(1, 1 << len(rows)):
        word ^= rows[(i & -i).bit_length() - 1]
        yield word


def _css(rows, n):
    mask = (1 << n) - 1
    return all((p & mask) == 0 or (p >> n) == 0 for p in rows)


def _histogram(rows, n):
    counts = [0] * (n + 1)
    if _css(rows, n):
        # Stream the larger factor and retain at most 2^12 words in this suite.
        xs = [p for p in rows if p < 1 << n]
        zs = [p >> n for p in rows if p >= 1 << n]
        small, large = sorted((xs, zs), key=len)
        supports = list(_span(small))
        for v in _span(large):
            for u in supports:
                counts[(u | v).bit_count()] += 1
    else:
        for p in _span(rows):
            counts[_weight(p, n)] += 1
    return tuple(counts)


@lru_cache(maxsize=32)
def _enumerate(rows, n):
    """Count both groups directly, including the identity in each."""
    normalizer = tuple(_kernel((_swap(s, n) for s in rows), 2 * n))
    return _histogram(rows, n), _histogram(normalizer, n), normalizer


@lru_cache(maxsize=32)
def _check_supports(rows, n, d):
    """Check every Pauli on each set of d-1 sites by rank and nullity.

    On T the zero-syndrome subspace contains the stabilizers supported in
    T by commutation. Compare dimensions to prove equality. Every smaller
    support extends to at least one such T.
    """
    equations = [_swap(s, n) for s in rows]
    columns = [
        sum(((row >> i) & 1) << j for j, row in enumerate(equations))
        for i in range(2 * n)
    ]
    pairs = list(zip(columns[:n], columns[n:]))
    for sites in combinations(range(n), d - 1):
        restricted = _basis(c for i in sites for c in pairs[i])
        nullity = 2 * len(sites) - len(restricted)
        if nullity:
            mask = sum(1 << i for i in sites)
            outside = ~(mask | (mask << n))
            projected = _basis(row & outside for row in rows)
            require(nullity == len(rows) - len(projected), "low-weight logical Pauli")


def _ball(n, d):
    return sum(comb(n, i) * 3**i for i in range((d - 1) // 2 + 1))


def verify(data: list[int]) -> None:
    """Check one catalog record, including both distance inequalities."""
    require(tuple(data[:3]) in PARAMETERS, "quantum parameters")
    n, k, d = data[:3]
    r = n - k
    require(len(data) == 7 + r + 2 * (n + 1), "quantum record length")
    css, low_count, ball, logical = data[3:7]
    rows = tuple(data[7:7 + r])
    offset = 7 + r
    claimed_a = data[offset:offset + n + 1]
    claimed_b = data[offset + n + 1:]
    require(all(0 < p < 1 << (2 * n) for p in (*rows, logical)), "Pauli range")
    for p, q in combinations(rows, 2):
        require((_swap(p, n) & q).bit_count() % 2 == 0, "noncommuting stabilizer")
    basis = _basis(rows)
    require(len(basis) == r, "dependent generators")
    require(css == int(_css(rows, n)) == int(n != 5), "CSS presentation")
    require(_weight(logical, n) == d, "logical weight")
    require(all((_swap(s, n) & logical).bit_count() % 2 == 0 for s in rows),
            "logical syndrome")
    require(_reduce(logical, basis) != 0, "logical in stabilizer")

    require(r >= 2 * (d - 1), "quantum Singleton bound")
    require(ball == _ball(n, d), "Pauli ball size")
    _check_supports(rows, n, d)
    a, b, _ = _enumerate(rows, n)
    require(list(a) == claimed_a and list(b) == claimed_b, "quantum enumerators")
    require(sum(a) == 1 << r and sum(b) == 1 << (n + k), "Pauli group orders")
    require(macwilliams(list(a), 4) == list(b), "quantum MacWilliams identity")
    require(a[:d] == b[:d] and a[d] < b[d], "quantum distance")
    require(low_count == sum(a[1:d]), "low stabilizer count")
    if n == 9:
        zz = [((1 << i) | (1 << j)) << n for i, j in combinations(range(n), 2)]
        require(_reduce(3 << n, basis) == 0, "missing Shor pair")
        require(sum(_reduce(p, basis) == 0 for p in zz) == low_count == 9,
                "Shor degeneracy")
    else:
        require(low_count == 0, "unexpected degeneracy")
        require(ball <= 1 << r, "nondegenerate quantum Hamming bound")
    if n == 5:
        require(ball == 1 << r and r == 2 * (d - 1), "five-qubit equalities")


def _generators(n):
    if n == 5:
        # Four cyclic shifts of XZZXI.
        return (
            0b01001 | (0b00110 << n),
            0b10010 | (0b01100 << n),
            0b00101 | (0b11000 << n),
            0b01010 | (0b10001 << n),
        )
    if n == 9:
        z = [(3 << (block + offset)) << n for block in (0, 3, 6) for offset in (0, 1)]
        return (*z, 0b111111, 0b111111 << 3)
    if n == 23:
        checks = binary_golay_checks()
    else:
        # Hamming parity checks have columns 1 through 2^m-1.
        checks = [sum(1 << i for i in range(n) if (i + 1) & (1 << j))
                  for j in range(n.bit_length())]
    return (*checks, *(p << n for p in checks))


def records():
    """Construct witnesses for the five codes in increasing block length."""
    for n, k, d in PARAMETERS:
        rows = _generators(n)
        a, b, normalizer = _enumerate(rows, n)
        basis = _basis(rows)
        logical = next(p for p in _span(normalizer)
                       if _weight(p, n) == d and _reduce(p, basis))
        yield [n, k, d, int(_css(rows, n)), sum(a[1:d]), _ball(n, d), logical,
               *rows, *a, *b]
