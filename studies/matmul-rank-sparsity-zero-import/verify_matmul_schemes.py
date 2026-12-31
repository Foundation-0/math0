"""Exact row-major U, V, W tables with W in output order.

Run with Python 3.10 or later. The integer search accepts only ternary steps.
The binary component check has no descent restriction. The support objective
counts coefficients before any sharing of intermediate sums.
"""
from collections import Counter, deque
from functools import cache
from hashlib import sha256
from itertools import combinations, permutations, product

ALPHABET = "0+-"


def parse(rows):
    return tuple(tuple(tuple({"+": 1, "-": -1, "0": 0}[x] for x in a)
                       for a in row.split()) for row in rows.strip().splitlines())


STRASSEN = parse("""
+00+ +00+ +00+
00++ +000 00+-
+000 0+0- 0+0+
000+ -0+0 +0+0
++00 000+ -+00
-0+0 ++00 000+
0+0- 00++ +000
""")

# fmm.univ-lille.fr/{2x3x3,3x3x3}_tensor.mpl.bz2, parameter l=1.
HOPCROFT_KERR = parse("""
000+00 +0--00000 +00+00
0+0000 0-00+-000 0+00+0
00+000 00-0000-+ 00+000
00000+ 00000--0+ 00000+
++0000 0+0000000 ++0000
+0+000 00+000000 +0++0+
+00-00 +-0000-00 +00000
0+0+00 0-0+00000 +000-0
000++0 000+00000 000++0
0+00-0 000+-00+0 0000+0
0000++ 00000+000 0++0++
+0+-00 00-000+00 +00+0+
0+00-- 00000+0-0 0++0+0
0++0-- 0000000+0 0++000
-0-+0+ 000000+00 000+0+
""")

LADERMAN = parse("""
0000+-000 0000+-000 0000+00-0
0000+00+0 0000+00+0 0000++000
00000000+ 00000000+ 00000000+
00000-000 +0-0+-++- 00000+000
-0+0-+--+ 0000000+0 0000000+0
0000000+0 00000+000 -0-0--+++
0000-+0-0 0000+-0+0 0000++0-0
+0-000000 0+-000000 0+00000-0
+00000+00 0+00000+0 0++000000
00+000000 0-+-0+--+ 00+000000
000000-00 00+000000 0+++0+---
-0+000-00 0+-0000+0 0++0000-0
000+0-000 +0-000000 000+00-00
000+00+00 +00000+00 000+0+000
0-+-0+--+ 000000+00 000000+00
000-0+-00 +0-000+00 000+0+-00
0-+0000-0 000+0-+00 +0+000-00
0+-000000 000+0-000 +00000-00
0+00000+0 000+00+00 +0+000000
0000+0000 000+00000 000+00000
000+00000 0+0000000 0000+0000
+00000000 +00000000 +00000000
0+0000000 0000+0000 0+0000000
""")


# arbenson/fast-matmul, codegen/algorithms/grey333-23-144.
GREY = parse("""
-000+0000 0000+0000 0000+0000
-+0000000 0000+0000 ++-000000
0+-00+000 000+0++00 00++00000
000+-0-+0 00000+000 000+0-000
000000-0+ 0000000+0 0000000+0
00+00-000 000+0++-+ 00+000000
000+0-000 +0+000000 0000++00+
00000+000 +0+00000+ 00+00+00+
000-00+-0 -0000+000 000+0-00-
0-00000+0 000-+0-00 +0-000000
+0000-000 +0+0000+0 00+0-0000
0-+000000 000000-00 -00-00000
00000-00+ 00000000+ 00000000+
0000000-0 +00+00+00 -0+000-00
0000000+- 000000-00 000000+00
000000+-0 +00000000 000+0-++-
+00000000 0+00+00+0 0+00+00+0
-000000+0 +000+0000 -0+0000+0
0+-0-+000 000+0+000 000-00000
+00000-00 +-00000-0 0000000+0
-00+00000 -+-000000 0000+0000
-0+000000 0000000+0 0++000000
000-00+00 00+00+000 00000000+
""")


def extend():
    """Multiply the first two columns by Strassen, then append four products."""
    def pad(v):
        return v[:2] + (0,) + v[2:] + (0,)

    def unit(n, i):
        return tuple(int(j == i) for j in range(n))

    extra = tuple((unit(4, 2*i+j), unit(6, 3*j+2), unit(6, 3*i+2))
                  for i, j in product(range(2), repeat=2))
    return tuple((u, pad(v), pad(w)) for u, v, w in STRASSEN) + extra


def sizes(s):
    return tuple(sum(x != 0 for a in mode for x in a) for mode in zip(*s))


def nnz(s):
    return sum(sizes(s))


def verify(shape, rank, s, modulus=0):
    a, b, c = shape
    if len(s) != rank:
        raise ValueError("wrong number of products")
    for term in s:
        if tuple(map(len, term)) != (a*b, b*c, a*c):
            raise ValueError("wrong factor sizes")
        for row in term:
            if not any(row) or any(type(x) is not int or x not in (-1, 0, 1) for x in row):
                raise ValueError("invalid factor")
    axes = (a, b, b, c, a, c)
    for i, j, k, l, m, n in product(*map(range, axes)):
        total = sum(u[i*b+j]*v[k*c+l]*w[m*c+n] for u, v, w in s)
        if modulus:
            total %= modulus
        if total != int(j == k and i == m and l == n):
            raise ValueError((shape, (i, j, k, l, m, n), total))


def reduce2(s):
    return tuple(tuple(tuple(x % 2 for x in a) for a in term) for term in s)


def combine(x, y, sign, binary):
    z = x + sign*y
    return z % 2 if binary else z


def shears(shape, s, binary):
    """Act by an elementary matrix and its inverse transpose on a shared index."""
    a, b, c = shape
    for dim, left, right in (
        (a, (0, b, False), (2, c, False)),
        (b, (0, 1, True), (1, c, False)),
        (c, (1, 1, True), (2, 1, True)),
    ):
        for (i, j), sign in product(permutations(range(dim), 2), (1,) if binary else (1, -1)):
            out = []
            for term in s:
                t = list(term)
                for (mode, stride, column), dst, src, factor in (
                    (left, i, j, sign), (right, j, i, -sign)
                ):
                    v = list(t[mode])
                    for r in range(len(v)//dim):
                        offset = r*dim if column else r
                        d = dst*stride + offset
                        v[d] = combine(v[d], v[src*stride + offset], factor, binary)
                    t[mode] = tuple(v)
                out.append(tuple(t))
            yield tuple(out)


def flips(s, binary):
    """For common A, replace B,C' by B+t B',C'-t C after sign alignment.

    Both term orders are used. Exchanging the two other modes is the
    reversed term order with an adjusted sign, already covered here.
    """
    for mode in range(3):
        j, k = (mode+1) % 3, (mode+2) % 3
        for i, h in permutations(range(len(s)), 2):
            x, y = list(s[i]), list(s[h])
            if x[mode] == y[mode]:
                align = 1
            elif not binary and all(a == -b for a, b in zip(x[mode], y[mode])):
                align = -1
            else:
                continue
            for sign in (1,) if binary else (1, -1):
                t, u = x.copy(), y.copy()
                t[j] = tuple(combine(a, b, sign, binary) for a, b in zip(x[j], y[j]))
                u[k] = tuple(combine(a, b, -sign*align, binary) for a, b in zip(y[k], x[k]))
                out = list(s)
                out[i], out[h] = tuple(t), tuple(u)
                yield tuple(out)


def search(shape, s, binary=False):
    """Steepest strict descent. Every accepted step is checked independently."""
    if binary:
        s = reduce2(s)
    rank = len(s)
    verify(shape, rank, s, 2 if binary else 0)
    path = [s]
    while True:
        best = s
        for move in (shears(shape, s, binary), flips(s, binary)):
            for t in move:
                if nnz(t) >= nnz(best):
                    continue
                if all(any(a) and max(map(abs, a)) <= 1 for term in t for a in term):
                    best = t
        if best == s:
            return path
        verify(shape, rank, best, 2 if binary else 0)
        path.append(best)
        s = best


CASES = (((2, 2, 2), 7, STRASSEN), ((2, 2, 3), 11, extend()),
         ((2, 3, 3), 15, HOPCROFT_KERR), ((3, 3, 3), 23, LADERMAN),
         ((3, 3, 3), 23, GREY))


def encode(s):
    return "\n".join(" ".join("".join(ALPHABET[x] for x in a) for a in t) for t in s)


@cache
def bases(d):
    """Unordered binary bases and corresponding duals, as bit masks."""
    result = []
    for basis in combinations(range(1, 1 << d), d):
        # Unique dot-product selectors exist exactly for independent rows.
        dual = []
        for x in basis:
            matches = [y for y in range(1, 1 << d)
                       if all((y & z).bit_count() % 2 == (x == z) for z in basis)]
            if len(matches) != 1:
                break
            dual.append(matches[0])
        if len(dual) == d:
            result.append((basis, tuple(dual)))
    return tuple(result)


@cache
def mode_cost(d, e, bits, dual_left, dual_right):
    """Support matrix indexed by two unordered binary bases."""
    table = {}
    for x, y in product(range(1, 1 << d), range(1, 1 << e)):
        mask = sum(y << (i*e) for i in range(d) if (x >> i) & 1)
        table[x, y] = sum((mask & row).bit_count() % 2 for row in bits)
    left = [b[dual_left] for b in bases(d)]
    right = [b[dual_right] for b in bases(e)]
    return tuple(tuple(sum(table[i, j] for i in x for j in y) for y in right)
                 for x in left)


def orbit_min(shape, s):
    """All binary basis triples up to permutations of the new coordinates.
    Shared indices use dual bases. Any unimodular integer image reduces
    to one of these images, and reduction can only remove support.
    """
    a, b, c = shape

    def pack(mode):
        return tuple(sorted(sum((x % 2) << i for i, x in enumerate(row)) for row in mode))

    u, v, w = map(pack, zip(*s))
    cu = mode_cost(a, b, u, False, False)
    cv = mode_cost(b, c, v, True, False)
    cw = mode_cost(a, c, w, True, True)
    return min(x+y+z for ui, wi in zip(cu, cw, strict=True)
               for x, vj in zip(ui, cv, strict=True)
               for y, z in zip(vj, wi, strict=True))


def component(shape, seed):
    """Exhaust the ordinary fixed-length binary flip component.
    Only term order is quotiented out. Basis actions commute with each flip,
    so it suffices to minimize support on the orbit of every visited vertex.
    """
    origin = tuple(sorted(reduce2(seed)))
    seen = {origin}
    queue = deque([origin])
    minima = Counter()
    while queue:
        s = queue.popleft()
        verify(shape, len(seed), s, 2)
        minima[orbit_min(shape, s)] += 1
        for t in flips(s, True):
            key = tuple(sorted(t))
            if key not in seen:
                seen.add(key)
                queue.append(key)
    return minima


def main():
    for d, expected in ((2, 3), (3, 28)):
        if len(bases(d)) != expected:
            raise ValueError("incomplete basis enumeration")
    for (shape, rank, s), expected in zip(CASES, (36, 48, 94, 153, 139), strict=True):
        verify(shape, rank, s)
        path = search(shape, s)
        binary = search(shape, s, True)
        z = path[-1]
        if [reduce2(t) for t in path] != binary:
            raise ValueError("the two descent paths disagree modulo two")
        if nnz(z) != expected or nnz(binary[-1]) != expected:
            raise ValueError("support mismatch")
        print(shape, rank, sizes(s), "Z", list(map(nnz, path)), sizes(z),
              "F2", list(map(nnz, binary)))
        floor = orbit_min(shape, s)
        if floor != (140 if s == GREY else expected):
            raise ValueError("unexpected orbit minimum")
        print("F2 orbit minimum", floor,
              "initial ordered F2 flips", sum(1 for _ in flips(reduce2(s), True)))
        print(sha256(encode(z).encode("ascii")).hexdigest())
        if nnz(z) < nnz(s):
            print(encode(z))
    minima = component((3, 3, 3), GREY)
    if (sum(minima.values()), min(minima), minima[139]) != (576, 139, 1):
        raise ValueError("unexpected component statistics")
    print("Grey F2 component, orbit minimum frequencies", sorted(minima.items()))


if __name__ == "__main__":
    main()
