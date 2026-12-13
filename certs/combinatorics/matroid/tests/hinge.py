"""Placements with and without a rank-17 bar minor."""


def hinge_cases():
    base = (0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1,
            1, 1, 1, 0, -1, 0, 0, 0, -1, 1, -1, -1)
    for turn in range(3):
        def rotate(coords):
            return tuple(coords[3*i + (j + turn) % 3] for i in range(8) for j in range(3))

        yield True, rotate(base)
        # Coalescing or displacing the two hinge points drops rank to 15 or 16.
        for index, value in ((0, 1), (3, 0), (0, -1), (3, -1)):
            yield False, rotate(base[:index] + (value,) + base[index + 1:])
        # Flatten one lobe, whose rows now have rank at most 2*5-3 = 7.
        for first in (2, 5):
            for axis in (1, 2):
                trial = list(base)
                for vertex in range(first, first + 3):
                    trial[3 * vertex + axis] = 0
                yield False, rotate(trial)
