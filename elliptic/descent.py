"""Two-isogeny descent with a rational lift or a local contradiction per class."""

from fractions import Fraction
from math import gcd, isqrt, lcm

from .models import require


# Ordered legs and hypotenuse. Positive triples correspond to x > n and y > 0.
_TRIANGLES = {
    5: (Fraction(3, 2), Fraction(20, 3), Fraction(41, 6)),
    6: (Fraction(3), Fraction(4), Fraction(5)),
    7: (Fraction(35, 12), Fraction(24, 5), Fraction(337, 60)),
}


def _classes(b):
    """Generate signed squarefree divisors, applying the real-place condition."""
    primes = []
    left = abs(b)
    for p in range(2, left + 1):
        if left % p == 0:
            primes.append(p)
            while left % p == 0:
                left //= p
    classes = [1] if b > 0 else [-1, 1]
    for p in primes:
        classes += [p * d for d in classes]
    return sorted(classes)


def _lift(b, d):
    """A small search is enough here. Failure alone proves nothing."""
    if d == 1:
        return 1, 0, 1
    for u in range(4):
        for v in range(1, 4):
            if gcd(u, v) != 1:
                continue
            z = d * u**4 + (b // d) * v**4
            if z < 0 or isqrt(z)**2 != z:
                continue
            w = isqrt(z)
            x = Fraction(d * u**2, v**2)
            y = Fraction(d * u * w, v**3)
            require(y**2 == x**3 + b * x, "quartic map")
            return u, v, w
    return None


def _obstruction(b, d):
    # Rescale by a unit to one of two disjoint projective charts.
    for p, modulus in ((2, 16), (3, 27), (5, 125), (7, 343)):
        if (2 * b) % p:
            continue
        squares = {w * w % modulus for w in range(modulus)}
        c = b // d
        if any((d + c * v**4) % modulus in squares for v in range(modulus)):
            continue
        if any((d * u**4 + c) % modulus in squares for u in range(0, modulus, p)):
            continue
        return modulus
    raise ValueError("unresolved local class")


def _torsion(n):
    """Prime-to-p torsion injects under good reduction at p."""
    sizes = []
    for p in (11, 19):
        require(n % p != 0, "bad auxiliary prime")
        sizes.append(1 + sum((x**3 - n*n*x - y*y) % p == 0
                             for x in range(p) for y in range(p)))
    a, b = sizes
    require(a % 19 != 0 and b % 11 != 0, "exceptional primary torsion")
    require(gcd(a, b) == 4, "torsion order")
    return a, b


def _triangle(n):
    a, b, c = _TRIANGLES[n]
    require(min(a, b, c) > 0 and a*a + b*b == c*c, "right triangle")
    require(a * b == 2 * n, "area")
    x = n * (a + c) / b
    y = 2 * n * x / b
    require(x > n and y > 0 and y*y == x**3 - n*n*x, "congruent point")
    sides = ((x*x - n*n) / y, 2*n*x / y, (x*x + n*n) / y)
    require(sides == (a, b, c), "triangle inverse")
    slope = (3 * x*x - n*n) / (2 * y)
    x2 = slope*slope - 2*x
    require(x2.denominator > 1, "integral double")
    scale = lcm(a.denominator, b.denominator, c.denominator)
    return (f"triangle {n} {a*scale} {b*scale} {c*scale} {scale} "
            f"{x.numerator} {x.denominator} {y.numerator} {y.denominator} "
            f"{x2.numerator} {x2.denominator}")


def rows():
    """Exhaust both Selmer groups. Every survivor has a global witness."""
    for n in (1, 2, 3, 5, 6, 7):
        sizes = []
        for b in (-n*n, 4*n*n):
            count = 0
            for d in _classes(b):
                point = _lift(b, d)
                if point is None:
                    yield f"quartic {n} {b} {d} obstruction {_obstruction(b, d)}"
                else:
                    u, v, w = point
                    require(w*w == d*u**4 + (b//d)*v**4, "quartic equation")
                    yield f"quartic {n} {b} {d} point {u} {v} {w}"
                    count += 1
            require(count > 0 and count & (count - 1) == 0, "Selmer order")
            sizes.append(count)
        left, right = sizes
        dim = (left * right).bit_length() - 1
        rank = dim - 2
        require(rank == int(n in _TRIANGLES), "rank")
        a, b = _torsion(n)
        yield f"descent {n} {left} {right} {dim} {rank} {a} {b}"
        if rank:
            yield _triangle(n)
