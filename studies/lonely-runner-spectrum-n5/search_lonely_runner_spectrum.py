"""Exact exploratory oracles. With no flags print the rational witness ledger."""
import argparse
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import gcd


def line_oracle(speeds):
    values = tuple(map(abs, speeds))
    if not all(values) or not values:
        raise ValueError("nonzero speeds required")
    best, time = Fraction(0), Fraction(0)
    for q in sorted({a + b for a, b in combinations_with_replacement(values, 2)}):
        for k in range(1, q // 2 + 1):
            p = min(min(u * k % q, -u * k % q) for u in values)
            if p * best.denominator > q * best.numerator:
                best, time = Fraction(p, q), Fraction(k, q)
    return best, time


def positive(v):
    x, y = v
    return v if x > 0 or x == 0 and y > 0 else (-x, -y)


def symmetries(rows):
    for transposed, sign in product((False, True), (1, -1)):
        yield tuple(sorted(positive((sign*y, x) if transposed else (x, sign*y))
                           for x, y in rows))


@lru_cache(maxsize=20000)
def vertices(triple):
    (a, b), (c, d), (e, f) = triple
    points = set()
    for s, t in product((-1, 1), repeat=2):
        x, y, z, w = a+s*c, b+s*d, a+t*e, b+t*f
        n = abs(x*w-y*z)
        if not n:
            continue
        # Kernel modulo one. The gcd of the first column gives the
        # number of choices of the first parameter at each second parameter.
        g = gcd(x, z)
        h = n // g
        u = pow(x//g, -1, abs(z)//g) if z else x//g
        v = (g-u*x)//z if z else 0
        for j in range(h):
            for k in range(g):
                r = (k*h-(u*y+v*w)*j) % n
                l = j*g
                common = gcd(r, l, n)
                points.add((r//common, l//common, n//common))
    return points


def plane_oracle(rows):
    rows = sorted(set(map(positive, rows)))
    if (0, 0) in rows or not any(a*d != b*c for (a, b), (c, d) in combinations(rows, 2)):
        raise ValueError("proper plane required")
    if len(rows) == 2:
        rows.append(rows[-1])
    # A noncentral maximum can be chosen where three coordinates
    # agree up to sign. Repetition covers two independent rows at 1/2.
    points = set()
    for triple in combinations(rows, 3):
        points.update(vertices(triple))
    # At a central point any two row differences up to sign vanish.
    # For >=3 spanning rows some sign choice gives independent differences.
    num, den = 0, 1
    answer = None
    for x, y, q in sorted(points, key=lambda v: (v[2], v[0], v[1])):
        m = q
        for a, b in rows:
            j = (a*x + b*y) % q
            if j > q-j:
                j = q-j
            if j < m:
                m = j
            if m*den <= num*q:
                break
        else:
            num, den = m, q
            answer = x, y, q
            if 2*num == den:
                break
    if answer is None:
        raise ArithmeticError("empty candidate set")
    return Fraction(num, den), answer


def planes():
    alphabet = sorted({positive(v) for v in product(range(-3, 4), repeat=2)} - {(0, 0)})
    for rows in combinations_with_replacement(alphabet, 5):
        a, b = rows[0]
        if any(a*d != b*c for c, d in rows) and min(symmetries(rows)) == rows:
            yield rows


def ledger():
    matches = {}
    for speeds in combinations(range(1, 17), 4):
        if gcd(*speeds) != 1:
            continue
        m, t = line_oracle(speeds)
        matches.setdefault(m, speeds)
        print("L", *speeds, m.numerator, m.denominator, t.numerator, t.denominator)
    data = []
    for rows in planes():
        m, (x, y, d) = plane_oracle(rows)
        data.append((rows, m, x, y, d))
    missing = {v for _, v, *_ in data} - matches.keys()
    # Look for short representatives beyond the initial speed box.
    for top in range(17, 65):
        if not missing:
            break
        for triple in combinations(range(1, top), 3):
            speeds = triple + (top,)
            if gcd(*speeds) != 1 or not any((a+b) % m.denominator == 0
                    for m in missing for a,b in combinations(speeds, 2)):
                continue
            m, t = line_oracle(speeds)
            if m in missing:
                matches[m] = speeds
                missing.remove(m)
                print("E", *speeds, m.numerator, m.denominator, t.numerator, t.denominator)
                if not missing:
                    break
    for rows, m, x, y, d in data:
        print("P", *(i for row in rows for i in row), m.numerator, m.denominator, x, y, d)


if __name__ == "__main__":
    argparse.ArgumentParser(allow_abbrev=False).parse_args()
    ledger()
