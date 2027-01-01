"""Construct and test all Cayley tables needed by the Ramsey orbit search.

No GAP, database or downloaded code is used. The external classification
input is the number of isomorphism types at each order, cited in ramsey.md.
"""

import collections
import itertools
import sys
import subprocess


def cyclic(n):
    return [[(x + y) % n for y in range(n)] for x in range(n)]


def vector(p):
    return [[(x // p + y // p) % p * p + (x + y) % p for y in range(p * p)] for x in range(p * p)]


def semi(a, b, action):
    """(x,u)(y,v) = (x + u(y), uv), in row order (u, x)."""
    h = len(a)
    return [
        [h * b[u][v] + a[x][action(u, y)] for v in range(len(b)) for y in range(h)]
        for u in range(len(b))
        for x in range(h)
    ]


def order36():
    for name, b in [("C4", cyclic(4)), ("V4", vector(2))]:
        for sign in (1, -1):
            yield f"C9_{name}_{sign}", semi(cyclic(9), b, lambda u, y: sign ** (u % 2) * y % 9)

        def linear(u, y):
            x, z = divmod(y, 3)
            if op == "J":
                for _ in range(u):
                    x, z = -z, x
            elif op == "independent":
                x *= (-1) ** (u % 2)
                z *= (-1) ** (u // 2)
            elif op == "reflect":
                x *= (-1) ** (u % 2)
            elif op == "negate":
                x, z = x * (-1) ** (u % 2), z * (-1) ** (u % 2)
            return x % 3 * 3 + z % 3

        for op in ["id", "negate", "reflect", "J" if name == "C4" else "independent"]:
            yield f"C3xC3_{name}_{op}", semi(vector(3), b, linear)

    def order3(u, y):
        x, z = divmod(y, 2)
        for _ in range(u % 3):
            x, z = z, x ^ z
        return x * 2 + z

    for name, b in [("C9", cyclic(9)), ("C3xC3", vector(3))]:
        yield "V4_" + name, semi(vector(2), b, order3)


def order40():
    def dicyclic(twist):
        # r^4=e, s^2=r^twist, s r s^-1 = r^-1, element r^i s^j.
        return [
            [
                4 * ((j + l) % 2) + (i + (-1) ** j * k + twist * j * l) % 4
                for l in range(2)
                for k in range(4)
            ]
            for j in range(2)
            for i in range(4)
        ]

    for name, b, multipliers in [
        ("C8", cyclic(8), [(1, 1), (-1, 1), (2, 1)]),
        ("C4xC2", semi(cyclic(4), cyclic(2), lambda u, y: y), [(1, 1), (-1, 1), (1, -1), (2, 1)]),
        ("C2xC2xC2", [[x ^ y for y in range(8)] for x in range(8)], [(1, 1), (-1, 1)]),
        ("D8", dicyclic(0), [(1, 1), (1, -1), (-1, 1)]),
        ("Q8", dicyclic(2), [(1, 1), (-1, 1)]),
    ]:
        for a, c in multipliers:
            # C8 uses the ordinary exponent u. For all other groups the low
            # digit u%4 is a rotation (or its parity suffices for C2^3).
            def action(u, y):
                return y * (a**u if name == "C8" else a ** (u % 4) * c ** (u // 4)) % 5

            yield f"C5_{name}_{a}_{c}", semi(cyclic(5), b, action)


def validate(g, n):
    r = list(range(n))
    if len(g) != n or g[0] != r or any(sorted(row) != r or row[0] != x for x, row in enumerate(g)):
        raise ValueError("group row")
    if any(g[g[x][y]][z] != g[x][g[y][z]] for x, y, z in itertools.product(r, repeat=3)):
        raise ValueError("associativity")

    def order(x):
        z = x
        for i in range(1, n + 1):
            if z == 0:
                return i
            z = g[z][x]
        raise ValueError("element order")

    # A distinguishing invariant, independent of vertex labels.
    orders = list(map(order, r))
    keys = [(orders[x], tuple(sorted(orders[y] for y in r if g[x][y] == g[y][x]))) for x in r]
    return tuple(sorted(collections.Counter(keys).items()))


def groups(n):
    if n == 18:
        yield "C18", cyclic(18)
        yield "D18", semi(cyclic(9), cyclic(2), lambda u, y: (-1) ** u * y % 9)
        for sign in (-1, 1):
            yield (
                f"C3xC3_C2_{sign}",
                semi(
                    vector(3),
                    cyclic(2),
                    lambda u, y: (-1) ** u * (y // 3) % 3 * 3 + sign**u * y % 3,
                ),
            )
        yield "C3xC3xC2", semi(vector(3), cyclic(2), lambda u, y: y)
    elif n == 20:
        yield "C20", cyclic(20)
        yield "D20", semi(cyclic(10), cyclic(2), lambda u, y: (-1) ** u * y % 10)
        yield "Dic5", semi(cyclic(5), cyclic(4), lambda u, y: (-1) ** u * y % 5)
        yield "F5", semi(cyclic(5), cyclic(4), lambda u, y: 2**u * y % 5)
        yield "C2xC10", semi(cyclic(10), cyclic(2), lambda u, y: y)
    elif n == 21:
        yield "C21", cyclic(21)
        yield "C7_C3", semi(cyclic(7), cyclic(3), lambda u, y: 2**u * y % 7)
    elif n == 36:
        yield from order36()
    elif n == 40:
        yield from order40()
    else:
        yield f"C{n}", cyclic(n)
        if n == 49:
            yield "C7xC7", vector(7)


def campaign(binary, layers):
    for sizes, n in [
        ((4, 6), 36),
        ((3, 10), 40),
        ((4, 7), 49),
        ((5, 5), 43),
        ((3, 11), 47),
        ((3, 12), 53),
        ((4, 8), 59),
        ((5, 6), 59),
        ((3, 3, 3, 3), 51),
    ]:
        h = n // layers
        if layers == 2 and len(sizes) > 2:
            continue
        mode = "normalized" if layers == 2 and n % 2 else ("bi" if layers == 2 else "group")
        cases = list(groups(h))
        sigs = [validate(g, h) for name, g in cases]
        expected = {18: 5, 20: 5, 21: 2, 36: 14, 40: 14, 49: 2}.get(h, 1)
        if len(cases) != len(set(sigs)) or len(cases) != expected:
            raise ValueError("missing or indistinguishable groups")
        for name, table in cases:
            how = "split" if name == "C7_C3" else mode
            args = [binary, how, str(n), str(h), "0", "1", *map(str, sizes)]
            rows = "\n".join(" ".join(map(str, row)) for row in table)
            r = subprocess.run(args, input=rows, text=True, capture_output=True)
            if r.returncode != 1 or "solutions=0" not in r.stderr or r.stdout:
                raise RuntimeError((r.stdout, r.stderr))
            print(sizes, n, name, r.stderr.strip(), flush=True)


if __name__ == "__main__":
    if len(sys.argv) != 3 or sys.argv[2] not in ("1", "2"):
        sys.exit("usage: python search/ramsey_groups.py BINARY 1|2")
    campaign(sys.argv[1], int(sys.argv[2]))
