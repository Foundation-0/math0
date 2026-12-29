"""Oracle A. Column action, integral row reduction and direct digit words."""
from itertools import combinations
from math import gcd


def require(test):
    if not test:
        raise ArithmeticError("matrix or enumeration invariant failed")


def smith(a, b, c, d):
    # Euclidean column reduction on row two. The first pivot divides row one
    # because a = d + m*c and b = -e*c. Column swaps may change orientation.
    while d:
        k = c // d
        a, b = b, a - k*b
        c, d = d, c - k*d
    if not c:
        require(a == b == 0)
        return 0, 0
    require(a % c == 0 and b % c == 0)
    a -= (a // c)*c
    require(a == 0)
    return abs(c), abs(b)


def companion_cases():
    for m in range(-12, 13):
        for e in [-1, 1]:
            a, b, c, d = 1, 0, 0, 1
            for n in range(1, 61):
                a, b, c, d = m*a-e*c, m*b-e*d, a, b
                s, t = smith(a-1, b, c, d-1)
                det = (a-1)*(d-1)-b*c
                trace = a+d
                require((trace**2 - (m*m-4*e)*c*c) == 4*e**n)
                require(s*t == abs(det))
                rows = [(a-1, b), (c, d-1), (23, 31), (23*m+31, -23*e)]
                # Index of the row lattice of the augmented observation.
                hidden = gcd(*(x*w-y*z for (x, y), (z, w) in combinations(rows, 2)))
                count = sum((a*x+b*y-x) % 32 == (c*x+d*y-y) % 32 == 0
                            for x in range(32) for y in range(32))
                aliases = sum(all((x*u+y*v) % 32 == 0 for u, v in rows)
                              for x in range(32) for y in range(32))
                print("M", m, e, n, trace, c, det, s, t, hidden, count, aliases)


def golden_geometry():
    # Intersect the observation kernel with each fixed set by direct iteration
    # on points of the 1145-grid. No period or slope is assumed.
    points = [(31*k % 1145, -23*k % 1145) for k in range(1145)]
    require(all((23*x+31*y) % 1145 == (54*x+23*y) % 1145 == 0
                for x, y in points))
    orbit = points
    for n in range(1, 457):
        orbit = [((x+y) % 1145, x) for x, y in orbit]
        fixed = [p for p, q in zip(points, orbit) if p == q]
        h = len(fixed)
        step, rem = divmod(1145, h)
        require(not rem and all(x % step == y % step == 0 for x, y in fixed))
        lengths = [(min(x, 1145-x)//step)**2 + (min(y, 1145-y)//step)**2
                   for x, y in fixed if (x, y) != (0, 0)]
        print("G", n, h, min(lengths, default=0))


def words():
    # Code binary cyclic words by sum_i w_i M^i e1 mod (M^n-I) Z^2.
    a, b, c, d = 1, 0, 0, 1
    basis = []
    for n in range(1, 17):
        basis.append((a, c))
        a, b, c, d = a+c, b+d, a, b
        det = abs((a-1)*(d-1)-b*c)
        seen = {}
        distances = []
        for w in range(1 << n):
            if w & (w >> 1) or (w & 1 and w >> (n-1)):
                continue
            x = y = 0
            for i, (u, v) in enumerate(basis):
                if w & (1 << i):
                    x += u
                    y += v
            key = (((d-1)*x-b*y) % det, ((a-1)*y-c*x) % det)
            bucket = seen.setdefault(key, [])
            distances.extend((w ^ z).bit_count() for z in bucket)
            bucket.append(w)
        require(len(seen) == det)
        print("W", n, len(seen), len(distances), min(distances, default=0))


def nonnegative(a, b, m):
    # Twice a+b*beta is r + b*sqrt(D).
    r = 2*a+m*b
    if b == 0:
        return a >= 0
    if r*b >= 0:
        return b > 0
    return (r > 0) == (r*r > (m*m+4)*b*b)


def ages():
    for m in range(1, 13):
        for q in range(2, 33):
            times = set()
            for p in range(1, q):
                if gcd(p, q) != 1:
                    continue
                a, b = p, 0
                for age in range(1, q*q+1):
                    a, b = b, a+m*b
                    digit = 0
                    while nonnegative(a-q, b, m):
                        digit += 1
                        a -= q
                    require(digit <= m)
                    if (a, b) == (p, 0):
                        require(digit < m)
                        times.add(age)
                        break
                else:
                    raise ArithmeticError("no pure return")
            require(len(times) == 1)
            print("A", m, q, times.pop())


if __name__ == "__main__":
    companion_cases()
    golden_geometry()
    words()
    ages()
