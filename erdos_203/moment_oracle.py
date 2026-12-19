"""Reconstruct characters, then intersect their kernels by triangular bases."""

from fractions import Fraction
from math import gcd


def _split(n):
    parts = {}
    i = 2
    while n > 1:
        if i * i > n:
            parts[n] = parts.get(n, 1) * n
            break
        if n % i:
            i += 1
        else:
            parts[i] = parts.get(i, 1) * i
            n //= i
    return parts


def _read_component(p, d, t, power):
    x = pow(2, d // power, p)
    y = pow(3, d // power, p)
    # Either the product or the first coordinate has full order.
    generator = x * y % p
    if pow(generator, power // t, p) == 1:
        generator = x
    lookup = {}
    v = 1
    for j in range(power):
        lookup[v] = j
        v = v * generator % p
    if len(lookup) != power or v != 1:
        raise AssertionError("incorrect primary order")
    u, w = lookup[x], lookup[y]
    scale = pow(u if u % t else w, -1, power)
    return u * scale % power, w * scale % power


def reconstruct(inventory):
    forms, base, groups = [], [], {}
    for p, d in inventory:
        parts = _split(d)
        q = max(parts)
        a, b, m = 0, 0, 1
        for t, power in parts.items():
            if t == q and q > 500:
                continue
            x, y = _read_component(p, d, t, power)
            a += m * (((x - a) * pow(m, -1, power)) % power)
            b += m * (((y - b) * pow(m, -1, power)) % power)
            m *= power
        forms.append((p, d, a, b))
        if q < 5:
            base.append(forms[-1])
            continue
        s = parts.pop(q)
        support = frozenset(parts).difference((2, 3))
        # Projective coordinate of a line modulo q, with q representing infinity.
        direction = None
        if s == q and q <= 500:
            direction = b * pow(a, -1, q) % q if a % q else q
        groups.setdefault(q, []).append((a, b, d // s, s, support, direction))
    return forms, base, groups


def _constants(q, size):
    plain = split = Fraction(0)
    for n in range(2, size + 1):
        # Extremisers are parallel lines or a pencil through a common point.
        cells = min(n, q) * q
        pencil = min(1 + (q-1)*n, q*q)
        denom = 3*n*(n-1)
        plain = max(plain, Fraction(5*cells - 2*q*q, denom))
        split = max(split, Fraction(5*pencil - 2*q*q, denom))
    return plain, split


def _basis(a, b, n):
    common = gcd(a, n)
    divisor = gcd(common, b)
    height = common // divisor
    width = n // common
    skew = -(b // divisor) * pow(a // common, -1, width) % width
    return width, skew, height


def _join(lattice, c, f, n):
    # Refine the basis by one more condition. A vector with odd coordinate
    # difference is equivalent to surjectivity onto the order-four quotient.
    w, r, h = lattice
    step, shift, rise = _basis(c*w, c*r + f*h, n)
    onto = (w*step | (w*shift + (r-h)*rise)) & 1
    return w*h*step*rise, onto


def _cost(q, group):
    plain, split = _constants(q, len(group))
    if plain == 0:
        return None
    if q > 500:
        raise AssertionError("omitted component contributes to a loss")
    pairs = crosses = deletions = money = 0
    for j, (a, b, k, s, support, slope) in enumerate(group):
        lattice = _basis(a, b, k)
        for c, f, n, t, other, direction in group[j+1:]:
            idx, remove = _join(lattice, c, f, n)
            cross = None not in (slope, direction) and slope != direction
            pairs += 1
            crosses += cross
            deletions += remove
            price = split if cross else plain
            r = len(support.union(other))
            num = 10**16 * price.numerator * (4 - remove) * 5**r
            den = 2 * s * t * idx * price.denominator * 3**r
            money -= (-num) // den
    return [q, len(group), str(plain), str(split), pairs, crosses, deletions, money]


def recount(groups):
    return [v for q in sorted(groups) if (v := _cost(q, groups[q]))]
