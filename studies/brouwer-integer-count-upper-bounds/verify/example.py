"""Check the hypothetical pair distribution in the length 30 example."""

from math import comb, perm

m = 156
counts = {0: 0, 1: 2800, 2: 4240, 3: 0, 4: 17140, 10: m}


def johnson(k, x):
    return sum(
        (-1) ** j
        * comb(k, j)
        * perm(x, k - j)
        * perm(10 + x, k - j)
        * perm(10 - x, j) ** 2
        for j in range(k + 1)
    )


def moment(k):
    return sum(number * comb(x, k) for x, number in counts.items())


if sum(counts.values()) != m * m:
    raise ArithmeticError
for r in range(1, 11):
    spectral = sum(number * johnson(r, x) for x, number in counts.items())
    slots = comb(30, r)
    t, remainder = divmod(m * comb(10, r), slots)
    separate = moment(r) - slots * t * t - remainder * (2 * t + 1)
    if min(spectral, separate) < 0:
        raise ArithmeticError
    print(r, "spectral", spectral, "separate excess", separate)

joint = 6 * moment(3) - 4 * moment(2)
minimum = 10 * m * 90 - 84 * 870
if (moment(2), moment(3), joint, minimum) != (114100, 87280, 67280, 67320):
    raise ArithmeticError
print("linked sum", joint, "required", minimum)


def score(x):
    return (
        21660912 * (perm(x, 3) - 2 * perm(x, 2))
        + 6048 * johnson(2, x)
        + 725 * johnson(3, x)
    )


lo = 21660912 * minimum
hi = m * (score(10) + (m - 1) * max(map(score, range(5))))
if lo - hi != 774334080:
    raise ArithmeticError
print("lower", lo, "upper", hi, "contradiction margin", lo - hi)
