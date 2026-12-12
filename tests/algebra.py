"""Independent spectral identities and small ambient-space checks."""

import sys
from itertools import product
from math import comb
from operator import mul
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from errorcodes import classical, simplex
from errorcodes.common import krawtchouk, macwilliams, require


# Nonzero weights only. Reed–Solomon counts follow separately by inclusion–exclusion.
SPARSE = {
    (2, 7, 4, 3): {3: 7, 4: 7, 7: 1},
    (2, 7, 3, 4): {4: 7},
    (2, 8, 4, 4): {4: 14, 8: 1},
    (3, 11, 6, 5): {5: 132, 6: 132, 8: 330, 9: 110, 11: 24},
    (3, 12, 6, 6): {6: 264, 9: 440, 12: 24},
    (2, 16, 5, 8): {8: 2 * (2**4 - 1), 16: 1},
    (2, 23, 12, 7): {7: 253, 8: 506, 11: 1288, 12: 1288, 15: 506, 16: 253, 23: 1},
    (2, 24, 12, 8): {8: 759, 12: 2576, 16: 759, 24: 1},
}
MDS = {(7, 6, 3, 4), (7, 6, 2, 5), (5, 5, 3, 3)}


def mds(q, n, d):
    # Given a support of size w, force j extra zeroes and exclude the zero word.
    return [1] + [comb(n, w) * sum(
        (-1)**j * comb(w, j) * (q**(w - d + 1 - j) - 1)
        for j in range(w - d + 1)
    ) for w in range(1, n + 1)]


def kernel(q, n, checks):
    """Count words of syndrome zero by scanning the entire ambient space."""
    counts = [0] * (n + 1)
    for word in product(range(q), repeat=n):
        if all(sum(map(mul, row, word)) % q == 0 for row in checks):
            counts[n - word.count(0)] += 1
    return counts


def involution(q, n):
    matrix = [[krawtchouk(i, j, n, q) for j in range(n + 1)] for i in range(n + 1)]
    for i, row in enumerate(matrix):
        for j, column in enumerate(zip(*matrix)):
            require(sum(map(mul, row, column)) == (q**n if i == j else 0),
                    "Krawtchouk matrix square")


def relaxation():
    # A feasible distance distribution of size 256 rules out any smaller
    # ordinary LP upper bound, even though no such linear code exists.
    primal, dual = simplex.solve(2, 15, 5)
    require(primal[0] > 0 and min(primal) >= 0 and not any(primal[1:5]), "support")
    require(sum(primal) == 256 * primal[0], "primal objective")
    require(len(primal) == len(dual) == 16, "LP dimensions")
    require(dual[0] > 0 and min(dual) >= 0, "dual coefficients")
    moments = [0] * 16
    for j in [0, *range(5, 16)]:
        # Form (1-z)^j (1+z)^(15-j) by successive linear factors.
        poly = [1]
        for index in range(15):
            sign = -1 if index < j else 1
            poly = [x + sign * y for x, y in zip([*poly, 0], [0, *poly])]
        for i, coefficient in enumerate(poly):
            moments[i] += primal[j] * coefficient
        value = sum(map(mul, dual, poly))
        require(value == 256 * dual[0] if j == 0 else value <= 0, "dual evaluation")
    require(min(moments) >= 0, "primal moments")


def main():
    expected = set(SPARSE) | MDS
    fields = set()
    for record in classical.records():
        key = tuple(record[:4])
        require(key in expected, "unexpected or repeated code")
        expected.remove(key)
        q, n, k, d = key
        a = record[-2 * (n + 1):-(n + 1)]
        b = record[-(n + 1):]
        if key in MDS:
            require(a == mds(q, n, d) and b == mds(q, n, k + 1), "MDS spectra")
        else:
            require(a == [1] + [SPARSE[key].get(i, 0) for i in range(1, n + 1)], "spectrum")
        require(macwilliams(b, q) == a, "reverse transform")
        involution(q, n)
        if q not in fields and q**n <= 3**11:
            h = [record[i:i + n] for i in range(5 + n * k, 5 + n * n, n)]
            require(kernel(q, n, h) == a, "syndrome kernel")
            fields.add(q)
    require(not expected and fields == {2, 3, 5, 7}, "coverage")
    involution(4, 23)
    relaxation()
    print("Algebra passed for 11 spectra, 4 syndrome kernels, Krawtchouk squares and LP size 256")


if __name__ == "__main__":
    main()
