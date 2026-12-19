"""Labeled edge cases, deliberate corruptions and additional differential probes."""

from fractions import Fraction as Q
from itertools import product
from random import Random

from positivity.classics import classics
from positivity.corpus import det_record, eft_record, gram_record, lift_record, separator_record
from positivity.dispersion import hankel
from positivity.polynomial import gram_map, multiply, norm, square_gram
from positivity.spectra import crossed, spectra


MAX = 2**127 - 1
MIN = -(2**127)


def boundaries():
    valid = [
        f"S 1 1 2 -1 0 -1 2 2 {MAX} 0 1 2",
        "E 256 4 256 64 16 4 1 512 0 32 0 2",
        f"D 1 {MAX} {MAX}", f"D 1 {MIN} {MIN}", "D 2 -1 0 1 1 0",
        "D 3 0 0 0 0 0 0 0 0 0 0", "D 3 3 -1 0 0 0 3 0 0 0 -1",
        "D 1 1 " + "0"*4500 + "1", "D\t1  0 -0\r",
        "S 4 4 1 -1 0 0 0 0 1 1 0 0 0 0", "S 1 0 1 -2 0 1 1 0",
        "G 4 1 1 1 0 0 0 16 1 0 0 0 8 1", "G 1 1 0 1 0 0",
        "L 1 0 2 1 2 0 1 1 1 2 0", "L 1 1 1 1 1 0 2 1 1 1 0 1 1 1 1",
        "L 1 2 1 1 1 0 1 1 2 1 0 1 2",
        "P 1 2 1 1 1 1 1 1 1 1 2 1 1 1 0",
    ]
    false = [
        "G 1 1 3 1 0 4 1 1 2 2 0 1 1 2 2 1",
        "G 1 1 1 -1 0 1 0 -1", "G 1 1 1 2 1 2 0 1 0 1 1 0",
        "G 1 1 2 1 0 1 2 2 0 1 1 1 -1 1",
        "G 1 1 2 1 0 1 2 2 0 1 1 -1 1 1", "G 1 1 0 1 0 1",
        "G 1 1 1 2 0 1 0 1", "D 2 1 0 1 1 0", "D 1 1 0",
        "S 1 1 1 1 0 1 -1 0", "S 1 1 1 -1 0 0",
        "S 1 1 1 -1 0 2 1 0 2 1", "S 1 1 1 1 0 1 1 0",
        "L 4 4 1 1 1 0 0 0 16 1 1 0", "P 1 1 1 1 1 1 1 1 1 1 1 0 1 1 0",
    ]
    invalid = [
        "", " ", "X 1", "D", "D 0 1", "D 33 0", "D 1 1", "D 1 1 1 1", "D 1 +1 1",
        "D 1 0_0 0", "D 1 0 0.0", "D 1 0 0\x00", "D 1 0\v0", "D 1 0 ⁰", "D 1 1/2 1",
        "G 1 1 1 2", "S 2 1 1 1 0", "L 1 1 1 1 1", "P 1 1 1 1", "G 2 1 0 1 1",
        "S 0 0 0 0", "S 5 0 0 0", "S 1 5 0 0", "S 1 1 1 -1 3 1 1 0",
        "S 1 1 1 0 0 1 1 0", "S 1 1 2 -1 0 -1 0 1 1 0", "S 1 1 0 129",
        "G 1 1 0 0", "G 1 1 0 1 9 1", "G 1 -1 1 -1 0 1 0 1",
        "G 1 1 0 2 0 0 0 0 0 0", "G 2 1 0 1 5 4 0", "G 1 1 0 1 -1 1",
        "G 1 0 0 1 0 0", "L 1 0 1 0 0", "L 1 5 1 0 1 1 0", "L 1 0 1 0 1 -1 0",
        "P 1 1 0 0 1 1 0 0", "P 1 1 0 1 0 1 1 2 0",
        "P 1 1 0 1 1 1 16 1 1 1 1 1 1",
        "E 1 3 1 1 1 1 1 2 0 2 0 2", "E 0 0 1 1 1 1 1 2 0 2 0 2",
        "E 1 17 0 0 0 0 0 0 0 0 0 0", "E 1 0 0 0 0 0 0 0 0 0 0",
    ]
    for label, group in (("PASS", valid), ("FAIL", false), ("INVALID", invalid)):
        for line in group:
            yield line, label


def overflows():
    # The mathematical answer may be true or false. C must abstain in both cases.
    return [
        f"D 1 {MAX+1} {MAX+1}", f"D 1 {MIN-1} 0", f"D 2 0 {MAX} {MAX} 2 2",
        f"D 2 0 {MAX} -1 1 1", f"D 2 0 0 {MIN} 1 0",
        f"G 1 2 1 {MAX} 0 1 0 1", f"L 1 0 1 1 1 0 1 1 1 {MAX} 0",
        f"S 1 1 1 -2 0 1 {MAX} 0", f"E 1 0 {MAX} 0 0 0 0 1 0 0 0 0",
        f"S 1 1 2 -1 0 -2 2 2 {MAX} 0 1 2",
    ]


def corruptions():
    """Each mutation changes a valid proof into a well-formed false claim."""
    for name, (p, y, r, squares) in classics().items():
        n = len(next(iter(p)))
        d = max(map(sum, p)) // 2
        for e in y:
            yield name + "-separator", separator_record(n, d, p, {**y, e: -y[e]})

        for i, (w, q) in enumerate(squares):
            for bad in [(w+1, q)] + [(w, {**q, e: 2*q[e]}) for e in q]:
                changed = squares[:i] + [bad] + squares[i+1:]
                yield name + "-lift", lift_record(n, p, r, changed)
        yield name + "-lift", lift_record(n, p, r-1, squares)

        b, a = square_gram(n, squares)
        target = multiply(p, norm(n))
        for i in range(len(a)):
            for j in range(i, min(i+2, len(a))):
                wrong = [row[:] for row in a]
                wrong[i][j] += 1
                wrong[j][i] = wrong[i][j]  # preserve symmetry
                yield name + "-gram", gram_record(n, target, b, wrong)

    data = spectra()
    for name in ("scalar", "continuum", "grid-facet", "infinity", "zero"):
        _, grid, h, a = data[name]
        for j in range(5):
            for delta in (-1, 1):
                wrong = list(a)
                wrong[j] += delta
                yield "crossing", eft_record(grid, h, wrong)

    h = data["continuum"][2]
    for shift in (0, 1):
        section = hankel(h, shift)
        words = det_record(section).split()
        for i in range(2, len(words)):
            wrong = words[:]
            wrong[i] = str(int(wrong[i]) + 1)
            yield f"hankel-{shift}", " ".join(wrong)

    for j in range(1, 5):
        h = tuple(Q(j, 5)**i for i in range(5))
        yield "grid", eft_record(4, h, crossed(h))  # correct denominator grid is 5
        for i in range(5):
            wrong = list(h)
            wrong[i] -= 1
            yield "moments", eft_record(0, wrong, crossed(wrong))


def differential():
    """Additional reproducible probes with no dependency on ambient random state."""
    random = Random(731)
    for n in range(1, 8):
        for _ in range(12):
            a = [[random.randrange(-5, 6) for _ in range(n)] for _ in range(n)]
            yield det_record(a)
            b = [(i,) for i in range(n)]
            symmetric = [[x + y for x, y in zip(row, col)] for row, col in zip(a, zip(*a))]
            yield gram_record(1, gram_map(1, b, symmetric), b, symmetric)
    for grid in range(4, 17):
        for j in (0, 1, grid-1, grid):
            h = [Q(j, grid)**i for i in range(5)]
            yield eft_record(grid, h, crossed(h))
    for h in product(range(3), repeat=5):
        yield eft_record(0, h, crossed(h))
