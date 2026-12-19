"""Direct inclusion-exclusion and equal division of each unanimity term."""

from fractions import Fraction


def decompose(worths):
    last = len(worths) - 1
    if (last < 1 or last & (last + 1) or worths[0]
            or any(type(x) not in (int, Fraction) for x in worths)):
        raise ValueError("invalid characteristic function")
    awards = [Fraction(0) for _ in range(last.bit_length())]
    terms = [Fraction(0)]
    for group in range(1, last + 1):
        cardinality = group.bit_count()
        value = Fraction(0)
        subset = group
        while True:
            if (cardinality - subset.bit_count()) % 2:
                value -= worths[subset]
            else:
                value += worths[subset]
            if subset == 0:
                break
            subset = (subset - 1) & group
        terms.append(value)
        payment = value / cardinality
        for player in range(len(awards)):
            if group & (1 << player):
                awards[player] += payment
    return tuple(terms), tuple(awards)
