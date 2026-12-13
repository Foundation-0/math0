"""Medial diagram states and the Tait specialization, in integer exponents."""

from collections import Counter
from math import comb


def medial(rotation):
    # Each dart d has corners 2*d (before), 2*d+1 (after).
    arc = {}
    for star in rotation:
        for d, following in zip(star, star[1:] + star[:1]):
            u, v = 2 * d + 1, 2 * following
            arc[u], arc[v] = v, u
    return arc


def writhe(arc):
    entering = set()
    here = 0
    while here not in entering:
        entering.add(here)
        here = arc[here ^ 2]
    if entering | {u ^ 2 for u in entering} != set(arc):
        raise ValueError("expected a single knot")
    # The two entering corners are on one end exactly at positive crossings.
    return sum(1 if (u in entering) == (u + 1 in entering) else -1
               for u in range(0, len(arc), 4))


def state_sum(arc, w):
    """Trace the two smoothings of every crossing and normalize the bracket."""
    m = len(arc) // 4
    result = Counter()
    for state in range(1 << m):
        unseen = set(arc)
        loops = 0
        while unseen:
            loops += 1
            corner = next(iter(unseen))
            while corner in unseen:
                unseen.remove(corner)
                other = corner ^ (3 if state & (1 << (corner // 4)) else 1)
                unseen.remove(other)
                corner = arc[other]
        # delta^(loops-1), delta = -A^2 - A^-2
        power = 2 * state.bit_count() - m - 3 * w
        for j in range(loops):
            degree = power + 4 * j - 2 * (loops - 1)
            result[degree] += (-1 if (loops - 1 + w) % 2 else 1) * comb(loops - 1, j)
    return {k: v for k, v in result.items() if v}


def certify(emit, polynomials):
    diagrams = {
        "K3": (((0, 2), (1, 4), (3, 5)), {1: 1, 3: 1, 4: -1}),
        "figure8": (((0, 2, 4), (3, 1, 6), (5, 7)), {-2: 1, -1: -1, 0: 1, 1: -1, 2: 1}),
    }
    for name, (rotation, expected) in diagrams.items():
        arc = medial(rotation)
        w = writhe(arc)
        m, rank = len(arc) // 4, len(rotation) - 1
        # A^(2r-m) T(-A^-4, -A^4) times the writhe normalization.
        powers = Counter()
        for (i, j), coefficient in polynomials[name].items():
            a = 2 * rank - m - 3 * w + 4 * (j - i)
            powers[a] += (-1 if (i + j + w) % 2 else 1) * coefficient
        powers = {a: v for a, v in powers.items() if v}
        if powers != state_sum(arc, w) or powers != {-4 * k: v for k, v in expected.items()}:
            raise ValueError("Jones specialization failed")
        terms = sorted((-a // 4, v) for a, v in powers.items())
        emit("jones." + name, w, len(terms), *(z for term in terms for z in term))
