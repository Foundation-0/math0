"""Negative wire records. No checker is consulted while making mutations."""

from itertools import combinations
from math import isqrt


def _line(tag, args):
    return (tag + " " + " ".join(map(str, args)) + "\n").encode("ascii")


def _replace(tag, args, index, value):
    return _line(tag, args[:index] + (value,) + args[index + 1:])


def _simplex(a):
    # Keep the signature sum equal to the rank. Flip one vertex bit
    # independently so that the inertia of the full diagram stays correct.
    r = a[0]
    yield "signature", _line("S", (r, r - 1, 0, 1, *a[4:]))
    yield "ideal-mask", _replace("S", a, 5, a[5] ^ (1 << (r - 1)))


def _diagrams():
    # A complete graph with weight cos(pi/m) has precisely one negative
    # direction here, and still has one after any vertex deletion.
    for r in range(4, 12):
        m = 4 if r == 4 else 3
        labels = (m,) * (r * (r - 1) // 2)
        yield "indefinite-link", _line("S", (r, r - 1, 1, 0, 1, 0, *labels))

    # Reducible diagram with a hyperbolic triangle and an isolated node.
    yield "disconnected", _line("S", (4, 3, 1, 0, 1, 0, 4, 4, 2, 4, 2, 2))

    for triangle in ((2, 3, 6, 1), (3, 3, 3, 2), (2, 4, 4, 1),
                     (2, 2, 0, 2), (2, 3, 7, 0), (0, 0, 0, 1),
                     (0, 2, 3, 1), (2, 3, 10**9, 2), (2, 3, 10**9 + 1, 1)):
        yield "angle-sum", _line("T", triangle)

    # False inertia claims for elliptic, affine, singular and indefinite
    # inputs. The all-parallel triangle exercises an isotropic pivot.
    for row in ((3, 2, 1, 0, 2, 3, 5), (3, 3, 0, 0, 2, 3, 6),
                (3, 2, 0, 1, 0, 0, 0), (3, 3, 0, 0, 4, 5, 6),
                (4, 3, 0, 1, 0, 2, 2, 2, 2, 0)):
        yield "gram-inertia", _line("G", row)
    # True inertia (6,1,0). The dense diagram also tests checked
    # intermediate operations in bounded arithmetic.
    labels = (6, 2, 3, 4, 5, 6, 5, 4, 4, 4, 2, 6, 6, 3, 2, 3, 2, 2, 5, 2, 5)
    yield "gram-growth", _line("G", (7, 5, 2, 0, *labels))
    for m in (-1, 1, 7, 2**32 + 3):
        yield "gram-order", _line("G", (3, 3, 0, 0, 2, 3, m))


def _chamber(a):
    n, k, ideals = a[:3]
    width = n + 1
    start = 3 + k * width
    if k == n:
        # Adding time leaves a strict interior point, but loses the
        # associated lightlike witness for an open set at infinity.
        time = len(a) - width
        yield "escape-nullity", _replace("V", a, time, a[time] + 1)
        yield "escape-boundary", _replace("V", a, time, a[time] - 1)
        yield "escape-direction", _replace("V", a, len(a) - 1, -a[-1])
        return

    # False orders include multiples which do give the identity but
    # are not minimal. All replacement orders are valid Coxeter labels.
    alternate = {0: 6, 2: 4, 3: 6, 4: 2}
    for i, m in enumerate(a[start:-width], start):
        yield "reflection-order", _replace("V", a, i, alternate[m])

    cap = start - width
    # Norm one and inner product -2 with the first norm-two mirror.
    # The angle invariant 8 is outside the crystallographic angle list.
    bad = (1, 1, -1) + (0,) * (n - 2)
    yield "root-pairing", _line("V", a[:cap] + bad + a[start:])
    yield "root-orientation", _replace("V", a, cap + 1, -1)
    null = (1, 1) + (0,) * (n - 1)
    yield "root-norm", _line("V", a[:cap] + null + a[start:])
    yield "vertex-count", _replace("V", a, 2, ideals - 1)

    # Remove the cap and all words involving it. Keep the old finite
    # volume claim despite an explicit escape ray in the punctured cone.
    remaining = tuple(m for (i, j), m in zip(combinations(range(k), 2),
                                              a[start:-width], strict=True)
                      if j != n)
    m = 4 * n * n
    square = sum(j * j for j in range(1, n))
    escape = (m * m + square + 1, m * m - square,
              *(2 * m * j for j in range(n - 1, 0, -1)))
    puncture = (n, n, ideals, *a[3:cap], *remaining, *escape)
    yield "dropped-wall", _line("V", puncture)
    # Scaling preserves the geometry but exceeds the protocol's ray bound.
    scaled = tuple(x * (1 << 30) for x in a[-width:])
    yield "ray-bound", _line("V", a[:-width] + scaled)


def _figure_eight(a):
    for i in range(6):
        yield "edge-product", _replace("F", a, i, a[i] + 1)
    for i in (1, 4):
        yield "shape-orientation", _replace("F", a, i, -a[i])
    for j in range(6, 22, 4):
        # Cycle three images, preserving permutation parity.
        p = a[j:j + 4]
        yield "face-pairing", _line("F", a[:j] + p[1:3] + p[:1] + p[3:] + a[j + 4:])
    for i in range(22, 32):
        for step in (-1, 1):
            yield "cusp-period", _replace("F", a, i, a[i] + step)
    # Both edge products are one in Q(sqrt(-7)). Linear holonomy fails
    # before any of the claimed translations can be compared.
    incomplete = (3, 1, 2, 3, 1, 8) + a[6:32] + (7,)
    yield "cusp-holonomy", _line("F", incomplete)


def _quadratics():
    for d, u, v in ((2, 3, 2), (3, 2, 1), (5, 9, 4)):
        # Positive Pell units x+y sqrt(d) have x^2-d y^2=1.
        # Thus x-y sqrt(d) is strictly positive even at extreme cancellation.
        x, y = 1, 0
        while x < 2**63:
            if x >= 2**48:
                for s in (-1, 1):
                    yield "pell-sign", _line("Q", (d, s * x, -s * y, -s))
            x, y = u * x + d * v * y, v * x + u * y

        # The claimed sign is correct. Only the d*b*b range check rejects.
        first = isqrt(((1 << 127) - 1) // d) + 1
        for b in (-first, first):
            if -(1 << 63) <= b < (1 << 63):
                sign = 1 if b > 0 else -1
                yield "quadratic-overflow", _line("Q", (d, sign, b, sign))
        yield "zero-sign", _line("Q", (d, 0, 0, 1))


def _syntax():
    for raw in (b"", b"X 2 1 0 1", b"Q +2 1 0 1", b"Q 02 1 0 1",
                b"Q 2 1 -0 1", b"Q 2 1 0 1 ", b" Q 2 1 0 1", b"Q  2 1 0 1",
                b"Q 2 1\t0 1", b"Q 2 1 0 1\x00", b"Q 2 1 0 1\xff",
                b"Q 2 9223372036854775808 0 1", b"Q 2 -9223372036854775809 0 -1",
                b"Q" + b" 0" * 193, b"Q 2 " + b"1" * 4096 + b" 0 1"):
        yield "syntax", raw + b"\n"


def mutants(catalog: bytes):
    """Yield (category, invalid LF-terminated record), deterministically."""
    for raw in catalog.splitlines():
        tag, *tokens = raw.split()
        args = tuple(map(int, tokens))
        if tag == b"S":
            yield from _simplex(args)
        elif tag == b"V":
            yield from _chamber(args)
        elif tag == b"F":
            yield from _figure_eight(args)
        else:
            raise ValueError("unexpected catalogue tag")
    yield from _diagrams()
    yield from _quadratics()
    yield from _syntax()
