"""An exact conditional sampling test for Proposition 6 of arXiv:2612.05894v1.

Write m = 16 for the number of draw labels and n = 9 for the matrix
dimension. Let U = V = (1,...,1)/3, so S = UV^T = J/9. The fixed sample
is (0,0),(0,1),(1,1),(1,2),...,(7,7),(7,8), in that order (zero based).
Compare UNIFORM even permutations of labels with uniform permutations
of either parity. For k=15 the batch size is one, with one unused label.
The claimed numbers are differences (even mean minus unrestricted mean)
of W_k and P_{T^perp}Y_k, at matrix entry (0,0), conditional on this sample.
No claim about a finite walk's distribution or random recovery follows.

Two independent integer recursions evaluate the signed means. A small
direct matrix enumeration also exercises repeated and relabelled draws.
The smaller model has U = V = ones/sqrt(3), S = J/3. Only S is needed.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import permutations
from math import factorial
import json


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def chain(m):
    """Expand the product. Swapping an unused slot with an identity slot
    cancels every summand except the longest chain of atom projections.
    Its inter-atom factors are n times adjacency in the label path, minus 1.
    """
    n = m // 2 + 1
    full = (1 << m) - 1

    @lru_cache(maxsize=None)
    def suffix(first, rest):
        if rest.bit_count() == 1:
            return 1
        total = 0
        sign = 1
        bits = rest
        while bits:
            edge = bits & -bits
            nxt = edge.bit_length() - 1
            interaction = n - 1 if abs(first - nxt) == 1 else -1
            total += sign * interaction * suffix(nxt, rest ^ edge)
            bits ^= edge
            sign = -sign
        return total

    coeff = [(-1)**i * suffix(i, full ^ (1 << i)) for i in range(m)]
    suffix.cache_clear()
    require(sum(coeff) == 0, "chain reversal sum")
    # Only labels 0 and 1 touch row zero. Only label 0 touches column zero.
    tangent = n * (2 * coeff[0] + coeff[1]) - sum(coeff)
    normal = n * n * coeff[0] - tangent
    scale = n * factorial(m)
    return (Fraction(-tangent, scale), Fraction(normal, scale)), coeff[0]


def all_subsets(dimension):
    """Keep the identities in every B factor. Store the alternating sum
    of ordered products on each subset, restricted to observed coordinates
    and scaled by n, so every vector starts from entries of n*S = J.
    """
    cells = [(i, j) for i in range(dimension - 1) for j in (i, i + 1)]
    size = len(cells)
    end = (1 << size) - 1
    # On T the single draw subtracts n^2 v_ij P_T(E_ij) from v.
    gram = [[dimension * ((a == c) + (b == d)) - 1
             for c, d in cells] for a, b in cells]
    table = [[1] * size]
    for subset in range(1, end + 1):
        out = [0] * size
        for h in range(size):
            if (subset >> h) & 1:
                sign = (-1)**((subset & ((1 << h) - 1)).bit_count())
                v = table[subset ^ (1 << h)]
                out = [z + sign * (x - v[h] * g)
                       for z, x, g in zip(out, v, gram[h])]
        table.append(out)
    # Put omitted label last. Y has a nonzero (0,0) only with label 0 first.
    w = sum((-1)**(size - 1 - h) * table[end ^ (1 << h)][0]
            for h in range(size))
    y = dimension**2 * sum((-1)**(size - 1 - h) * table[end ^ 1 ^ (1 << h)][0]
                            for h in range(1, size))
    # P_T Y = -W in this signed sum since the shorter tail cancels.
    scale = dimension * factorial(size)
    return Fraction(w, scale), Fraction(y + w, scale)


def direct_four(cells, degree):
    """Enumerate all raw 3 by 3 matrices with four labelled samples.
    For k=2, sum across both choices within each of the two batches.
    """
    require(len(cells) == 4 and degree in (2, 3, 4), "four-label control")
    total_w = total_normal = 0
    terms = 0
    for p in permutations(range(4)):
        inversions = sum(a > b for j, a in enumerate(p) for b in p[j+1:])
        sign = (-1)**inversions
        choices = ([p[:degree]] if degree >= 3 else
                   [(a, b) for a in p[:2] for b in p[2:]])
        for word in choices:
            z = [[1] * 3 for _ in range(3)]
            for idx in reversed(word):
                i, j = cells[idx]
                atom = [[0] * 3 for _ in range(3)]
                atom[i][j] = 9 * z[i][j]
                row = [sum(r) // 3 for r in atom]
                col = [sum(c) // 3 for c in zip(*atom)]
                mean = sum(row) // 3
                projected = [[a + b - mean for b in col] for a in row]
                z = [[a - b for a, b in zip(x, y)] for x, y in zip(z, projected)]
            total_w += sign * z[0][0]
            total_normal += sign * (atom[0][0] - projected[0][0])
            terms += 1
    return Fraction(total_w, 3 * terms), Fraction(total_normal, 3 * terms)


def main():
    small = [(0, 0), (0, 1), (1, 1), (1, 2)]
    expected = (Fraction(-3, 8), Fraction(3, 4))
    require(direct_four(small, 2) == (0, 0), "two unused label slots")
    require(direct_four(small, 3) == expected == chain(4)[0] == all_subsets(3),
            "small three-way check")
    require(direct_four([small[1], small[0], *small[2:]], 3)
            == tuple(-x for x in expected), "transposition must negate both")
    repeat = [small[0], *small[:3]]
    for k in (3, 4):
        require(direct_four(repeat, k) == (0, 0), "duplicate draws must cancel")
    pair, leading = chain(16)
    require(leading == 6684165696717, "first chain weight")
    require(pair == all_subsets(9), "independent subset sum")
    require(pair == (Fraction(-9168951573, 28700672000),
                     Fraction(9168951573, 3587584000)), "endpoint fractions")
    require(all(x != 0 for x in pair), "unrestricted substitution must fail")
    print(json.dumps({"m": 16, "n": 9, "k": 15, "batch_size": 1,
                      "even_minus_full_W00": str(pair[0]),
                      "even_minus_full_normal_Y00": str(pair[1]),
                      "chain_first": leading, "subsets": 65536,
                      "four_label_controls": "PASS", "independent_DP": "PASS"},
                     sort_keys=True, allow_nan=False))


if __name__ == "__main__":
    main()
