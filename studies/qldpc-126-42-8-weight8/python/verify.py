from itertools import combinations
from math import comb
import sys

p, n = 21, 126

# Generator supports in F_2[C_21].
A = [[[17, 19], [7], [5]],
     [[9], [3, 6], [8]]]

B = [[[7, 20], [10], [3]],
     [[15], [1, 16], [18]]]


def mask(J):
    return sum(1 << j for j in J)


def lift(C, D, sign):
    return [
        mask(21*j + (t + sign*s) % 21
             for j, ss in enumerate(c+d)
             for s in ss)
        for c, d in zip(C, D)
        for t in range(p)
    ]


X, Z = lift(A, B, 1), lift(B, A, -1)

LX = mask([0, 1, 33, 39, 60, 85, 97, 122])
LZ = mask([0, 2, 4, 57, 62, 64, 116, 118])


def rank(M):
    # Independent implementation 1.
    # Packed-integer elimination using highest-bit pivots.
    basis = {}
    for x in M:
        while x:
            i = x.bit_length() - 1
            if i not in basis:
                basis[i] = x
                break
            x ^= basis[i]
    return len(basis)


def rank2(M):
    # Independent implementation 2.
    # Dense binary Gauss-Jordan elimination.
    a = [[(x >> j) & 1 for j in range(n)] for x in M]
    r = 0

    for j in range(n):
        i = next(
            (i for i in range(r, len(a)) if a[i][j]),
            None
        )
        if i is None:
            continue

        a[i], a[r] = a[r], a[i]

        for k in range(len(a)):
            if k != r and a[k][j]:
                a[k] = [
                    u ^ v for u, v in zip(a[k], a[r])
                ]

        r += 1

    return r


def cols(M):
    return [
        mask(i for i, x in enumerate(M) if (x >> j) & 1)
        for j in range(n)
    ]


def dot(x, y):
    # Integer overlap before reduction modulo two.
    return (x & y).bit_count()


def verify(X, Z, lx, lz, w, q, d):
    assert {dot(x, z) % 2 for x in X for z in Z} == {0}

    assert n - rank(X) - rank(Z) == 42

    for H, S, u in [(Z, X, lx), (X, Z, lz)]:
        assert len(H) == rank(H) == rank2(H) == 42

        assert all(
            0 < r < 1 << n and r.bit_count() == w
            for r in H
        )

        assert max(c.bit_count() for c in cols(H)) == q

        assert u.bit_count() == d
        assert all(dot(u, r) % 2 == 0 for r in H)

        assert rank(S + [u]) == 43
        assert rank2(S + [u]) == 43


def small(h):
    # All syndromes of supports of size at most three.
    d = {0: 0}

    for i, a in enumerate(h):
        d[a] = 1 << i

        for j in range(i):
            b = a ^ h[j]
            d[b] = (1 << i) | (1 << j)

            for k in range(j):
                d[b ^ h[k]] = (
                    (1 << i) | (1 << j) | (1 << k)
                )

    # Equality proves injectivity on all these supports.
    assert len(d) == sum(
        comb(n, r) for r in range(4)
    ) == 333502

    return d


def four(h):
    for i, j, k, l in combinations(range(n), 4):
        yield h[i] ^ h[j] ^ h[k] ^ h[l], i, j, k, l


def lower(H):
    h = cols(H)
    d = small(h)

    count = 0

    for s, *_ in four(h):
        # A match would give a nonzero kernel word
        # of weight at most seven.
        assert s not in d
        count += 1

    assert count == comb(n, 4) == 10009125

    print(
        len(d), count,
        "no nonzero kernel word below 8"
    )


if not __debug__:
    raise RuntimeError("Run without -O")

verify(X, Z, LX, LZ, 8, 3, 8)

assert dot(LX, LZ) == 1

lower(Z)
lower(X)

print("EXACT_CERTIFIED [[126,42,8,8]]")


# Optional exact fixed-weight decoder comparison.
# Uses approximately 1.3 GB of memory.
def failures(H, S):
    h = cols(H)
    low = small(h)

    first, ties = {}, {}
    lost = 0

    for s, i, j, k, l in four(h):
        e = (1 << i) | (1 << j) | (1 << k) | (1 << l)

        if s in low:
            # Choose the unique lighter correction.
            lost += (rank(S + [e ^ low[s]]) > 42)

        elif s not in first:
            first[s] = e

        else:
            # Partition equal-weight corrections into
            # stabilizer-equivalence classes.
            bins = ties.setdefault(s, {first[s]: 1})

            rep = next(
                (r for r in bins if rank(S + [r ^ e]) == 42),
                e
            )

            bins[rep] = bins.get(rep, 0) + 1

    # Choose the largest minimum-weight logical coset.
    return lost + sum(
        sum(b.values()) - max(b.values())
        for b in ties.values()
    )


if "--weight9" in sys.argv:
    # Existing Challenge code 126-42-8, check weight nine.
    def prev(seeds):
        return [
            mask(j//21*21 + (j+t) % 21 for j in row)
            for row in seeds
            for t in range(21)
        ]

    P = prev([
        [10, 20, 23, 28, 51, 78, 100, 108, 121],
        [2, 7, 30, 52, 62, 79, 87, 100, 120]
    ])

    Q = prev([
        [5, 27, 47, 60, 77, 82, 85, 95, 117],
        [5, 18, 26, 48, 75, 98, 103, 106, 116]
    ])

    verify(
        P, Q,
        mask([8, 16, 29, 30, 63, 68, 86, 96]),
        mask([28, 33, 50, 67, 82, 100, 112, 120]),
        9, 4, 8
    )

    lower(Q)
    lower(P)


if "--compare" in sys.argv:
    # Existing Challenge code 126-42-7-b.
    # Translations in C3 x C7.
    def old(seeds):
        return [
            mask(
                (j//21)*21 + 7*((j//7+a) % 3) + (j+b) % 7
                for j in row
            )
            for row in seeds
            for a in range(3)
            for b in range(7)
        ]

    U = old([
        [9, 20, 28, 42, 75, 81, 89, 112],
        [18, 21, 29, 48, 79, 100, 102, 110]
    ])

    V = old([
        [12, 31, 33, 44, 73, 84, 104, 106],
        [10, 16, 23, 56, 71, 82, 98, 105]
    ])

    verify(
        U, V,
        mask([29, 42, 48, 50, 76, 110, 112]),
        mask([8, 28, 59, 88, 99, 107, 112]),
        8, 3, 7
    )

    for H, S, expected in [
        (Z, X, 57897),
        (X, Z, 57897),
        (V, U, 52164),
        (U, V, 52164)
    ]:
        f = failures(H, S)
        print(f, "/", comb(n, 4))
        assert f == expected
