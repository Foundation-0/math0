from fractions import Fraction as F
from math import gcd, isqrt


def need(ok, why):
    if not ok:
        raise RuntimeError(why)


def lower(k, l, n):
    z = k*l
    red = list(range(1, k)) + list(range(z, n+1))
    blue = range(k, z)
    need(n >= z and len(red)+len(blue) == n, "partition")
    mask = sum(1 << x for x in red)
    sums = 1
    for _ in range(k):
        out = 0
        for x in red:
            out |= sums << x
        sums = out & ((1 << (n+1))-1)
    need(not sums & mask, "red collision")
    need(F(l, blue[-1]) > F(1, blue[0]), "blue range")


def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))


def extension(k, l):
    """The canonical colouring of [1, p], p = k*l+k-1 prime, with p coloured blue.

    Checks (exactly) that it has no red solution of the k-sum equation and no blue
    solution of the l-term reciprocal equation, which gives F(k, l) >= k*l+k.
    This is Theorem 4.1 of Gaiser-Zavhorodko (arXiv:2612.02949v1); here it is only
    checked for the (k, l) the oracle visits, not proved in Lean."""
    z, p = k*l, k*l+k-1
    need(is_prime(p) and k >= 4 and l >= k*k, "prime domain")
    red = list(range(1, k)) + list(range(z, p))
    mask = sum(1 << x for x in red)
    sums = 1
    for _ in range(k):
        out = 0
        for x in red:
            out |= sums << x
        sums = out & ((1 << (p+1))-1)
    need(not sums & mask, "red collision")
    # Blue vertices are [k, z-1] and p.  A blue solution avoiding p has
    # sum >= l/(z-1) > 1/k >= 1/y (as in `lower`).  A solution using p exactly m
    # times (1 <= m <= l): the other l-m terms have denominators < p, so their sum R
    # has denominator coprime to p, hence so must 1/y - m/p; and R lies in
    # [(l-m)/(z-1), (l-m)/k].
    need(F(l, z-1) > F(1, k), "blue range")
    for m in range(1, l+1):
        for y in list(range(k, z)) + [p]:
            t = F(1, y) - F(m, p)
            if t.denominator % p == 0:
                continue
            if m == l:
                need(t != 0, "blue solution through p")
            else:
                need(not F(l-m, z-1) <= t <= F(l-m, k), "blue solution through p")


def edge(k, l, n, color, y, xs):
    need(color in (0, 1), "color")
    need(len(xs) == (l if color else k), "arity")
    vertices = frozenset([y] + xs)
    need(all(type(x) is int and 1 <= x <= n for x in vertices), "vertex")
    if color:
        need(sum((F(xs.count(x), x) for x in set(xs)), F()) == F(1, y),
             "reciprocal")
    else:
        need(sum(xs) == y, "linear")
    return color, vertices


def refute(edges, colors, order=()):
    while True:
        before = len(colors)
        free = set()
        for c, vs in edges:
            if any(colors.get(x) == 1-c for x in vs):
                continue
            left = vs - colors.keys()
            if not left:
                return True
            if len(left) == 1:
                colors[next(iter(left))] = 1-c
            else:
                free.update(left)
        if len(colors) == before:
            if not free:
                return False
            x = next((j for j in order if j in free), min(free))
            return all(refute(edges, {**colors, x: c}, order) for c in (0, 1))


def balanced(m, d):
    a, r = divmod(d, m)
    return [a]*(m-r) + [a+1]*r


def upper(k, l, t, q, n):
    m, z = k-1, k*l
    need(k >= 4 and l >= k*k, "domain")
    need(1 <= t < m and m <= q <= m*m, "offset")
    need(n == z+q, "endpoint")
    edges = set()

    def add(c, y, xs):
        edges.add(edge(k, l, n, c, y, xs))

    def search(b, pads, p):
        d = sum(pads)
        for r in range(min(l, (p-1)//b+1)):
            rem = F(1, b)-F(r, p)
            mid = (l-r)/rem
            if mid.denominator != 1:
                continue
            y = int(mid)
            u, v = y-d, y+d
            if not 1 <= u < v <= n:
                continue
            a = (rem-F(l-r, v))/(F(1, u)-F(1, v))
            if a.denominator != 1 or not 0 < a < l-r:
                continue
            j = int(a)
            add(1, b, [p]*r + [y]*(l-r))
            add(0, y, [u]+pads)
            add(0, v, [y]+pads)
            add(1, b, [p]*r + [u]*j + [v]*(l-r-j))
            return True
        return False

    add(1, k, [z]*l)
    add(1, 1, [l]*l)
    add(0, z, [l]*k)
    add(0, k, [1]*k)
    for p in (m, 2*m):
        search(1, [k]*m, p)
        search(1, [k]*(m-1)+[p], 1)
    for p in (2*m, 4*m):
        search(2, [1]*m, p)
        for j in range(4):
            search(2, [1]*(m-j)+[p]*j, 2)
    for b in range(3, k):
        for d in range(m, m*(b-1)+1):
            if search(b, balanced(m, d), b):
                break
    if m == 4:
        search(3, [1, 2, 2, 4], 3)
    u = z-k*t
    add(0, z, [u]+balanced(m, k*t))
    add(0, n, [z]+balanced(m, q))
    a = (F(1, k)-F(l, n))/(F(1, u)-F(1, n))
    need(a.denominator == 1 and 0 < a < l, "multiplicity")
    add(1, k, [u]*int(a)+[n]*(l-int(a)))
    need(refute(edges, {}, (1, 2, k, m, 2*m, 4*m)), "satisfiable")


def controls():
    def check(c, y, xs):
        return edge(4, 22, 91, c, y, xs)

    bad = [
        ("domain", lambda: upper(3, 22, 1, 2, 68)),
        ("domain", lambda: upper(4, 15, 1, 3, 63)),
        ("offset", lambda: upper(4, 22, 0, 3, 91)),
        ("offset", lambda: upper(4, 22, 3, 3, 91)),
        ("endpoint", lambda: upper(4, 22, 1, 3, 90)),
        ("endpoint", lambda: upper(4, 22, 1, 3, 92)),
        ("red collision", lambda: lower(4, 22, 91)),
        ("multiplicity", lambda: upper(4, 23, 1, 3, 95)),
        ("linear", lambda: check(0, 90, [88, 1, 1, 1])),
        ("reciprocal", lambda: check(1, 4, [84]*10+[91]*12)),
        ("reciprocal", lambda: check(1, 5, [84]*9+[91]*13)),
        ("arity", lambda: check(1, 4, [84]*9+[91]*12)),
        ("vertex", lambda: check(1, 4, [0]*22)),
        ("vertex", lambda: check(0, 92, [89, 1, 1, 1])),
        ("color", lambda: check(2, 4, [1]*4)),
        ("prime domain", lambda: extension(4, 18)),
        ("prime domain", lambda: extension(3, 17)),
        ("satisfiable", lambda: need(refute([check(0, 4, [1]*4)], {}),
                                     "satisfiable")),
    ]
    for why, test in bad:
        try:
            test()
        except RuntimeError as exc:
            if str(exc) != why:
                raise
        else:
            raise RuntimeError("accepted " + why)
    return len(bad)


def main():
    near = exact = 0
    for k in range(4, 21):
        m = k-1
        for l in range(k*k, k*k+40):
            t = 2-l%2
            lower(k, l, k*l+m-1)
            upper(k, l, t, k*t, k*l+k*t)
            near += 1
        for t in range(1, m):
            step = (k*t+m)//gcd(k*t+m, m)
            first = t+step*((k*k-t+step-1)//step)
            for l in (first, first+step, first+5*step):
                lower(k, l, k*l+m-1)
                upper(k, l, t, m, k*l+m)
                exact += 1
    ext = 0
    for k in range(4, 9):
        for l in range(k*k, k*k+80):
            if is_prime(k*l+k-1):
                extension(k, l)
                ext += 1
    need(ext > 0, "no prime case")
    print("bounds", near, "sharp", exact, "prime-extension", ext,
          "rejected", controls())


if __name__ == "__main__":
    main()
