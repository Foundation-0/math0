"""Small hand-checkable certificates and deterministic rational families."""

from fractions import Fraction as Q


def encode(kind, name, a, b, c, **witness):
    def strings(values):
        return [str(v) for v in values]

    return dict(kind=kind, name=name, A=list(map(strings, a)), b=strings(b),
                c=strings(c), **{k: strings(v) if isinstance(v, list) else str(v)
                                 for k, v in witness.items()})


def records():
    examples = [
        encode("optimal", "two-products", [[1, 1], [2, 1], [0, 1]], [4, 6, 3],
               [3, 2], x=[2, 2], y=[1, 1, 0], value=10),
        encode("optimal", "thirds", [[2, 1], [1, 2]], [1, 1], [1, 1],
               x=[Q(1, 3)] * 2, y=[Q(1, 3)] * 2, value=Q(2, 3)),
        encode("optimal", "negative-value", [[-1]], [-2], [-3],
               x=[2], y=[3], value=-6),
        encode("optimal", "flat-face", [[1, 1]], [7], [1, 1],
               x=[Q(1, 2), Q(13, 2)], y=[1], value=7),
        encode("optimal", "empty", [], [], [], x=[], y=[], value=0),
        encode("infeasible", "disjoint-bounds", [[1], [-1]], [1, -2], [3],
               y=[1, 1], contradiction=-1),
        encode("infeasible", "empty-columns", [[]], [-1], [],
               y=[1], contradiction=-1),
        encode("unbounded", "linked-growth", [[1, -2], [-1, 0]], [0, -1],
               [2, -1], x0=[1, 1], d=[2, 1], slope=3),
        encode("unbounded", "no-rows", [], [], [Q(1, 17)],
               x0=[0], d=[1], slope=Q(1, 17)),
    ]
    for k in range(1, 13):
        # Set b and c from complementary nonnegative slacks. The zero
        # coordinates of the two witnesses allow strictly slack inequalities.
        m, n = 2 + k % 4, 2 + k % 5
        a = [[Q((i * 5 - j * 3 + k) % 13 - 6, j + 1) for j in range(n)]
             for i in range(m)]
        x = [Q(j, k + 1) for j in range(n)]
        y = [Q(i, k + 2) for i in range(m)]
        b = [sum(row[j] * x[j] for j in range(n)) for row in a]
        c = [sum(a[i][j] * y[i] for i in range(m)) for j in range(n)]
        b[0] += Q(1, k)
        c[0] -= Q(1, k + 1)
        value = sum(c[j] * x[j] for j in range(n))
        examples.append(encode("optimal", f"paired-{k}", a, b, c,
                               x=x, y=y, value=value))

        # Combining the first two rows eliminates x_1. Even arbitrarily
        # small strict margins survive the exact comparison.
        eps = Q(1, 2 ** (6 * k))
        examples.append(encode("infeasible", f"separation-{k}",
                               [[k, 1], [-1, 0], [0, -1]], [k - eps, -1, 0],
                               [1, -1], y=[1, k, 0], contradiction=-eps))
        examples.append(encode("unbounded", f"escape-{k}", [[1, -k], [0, -1]],
                               [0, -1], [1, eps - k], x0=[0, 1], d=[k, 1],
                               slope=eps))
    return examples
