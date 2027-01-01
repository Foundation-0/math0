"""Exact checks for the signed split-shift flow. Run with python3 -I -B."""
from fractions import Fraction
from itertools import combinations, product
from math import comb, lcm


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


# Pairs represent a + b sqrt(17).
def q(a, b=0):
    return Fraction(a), Fraction(b)


def qadd(x, y):
    return x[0] + y[0], x[1] + y[1]


def qsub(x, y):
    return x[0] - y[0], x[1] - y[1]


def qmul(x, y):
    a, b = x
    c, e = y
    return a*c + 17*b*e, a*e + b*c


def qsign(x):
    a, b = x
    # The larger magnitude summand decides, with equality only at zero.
    z = a if a*a > 17*b*b else b
    return (z > 0) - (z < 0)


def qframe(x):
    """A = R^{-1} T."""
    u = tuple(a if qsign(qsub(a, b)) <= 0 else b
              for a, b in zip(x, x[1:] + x[:1]))
    return tuple(qadd(qsub(a, b), c) for a, b, c in zip(x, u, u[2:] + u[:2]))


def contraction():
    h = q(Fraction(-3, 2), Fraction(1, 2))
    require(qsign(h) > 0 and qsign(qsub(q(1), h)) > 0, "lambda range")
    require(qadd(qmul(h, h), qmul(q(3), h)) == q(2), "lambda polynomial")
    base = ((1, 1, 0, 2, 2, 2, 2), (0, 3, 2, 2, 1, 1, 1), (2, 2, 1, 2, 0, 0, 3))
    w = ((q(1), h, q(-2), qsub(q(-1), h), q(0), q(0), q(2)),
         (qsub(q(-1), h), q(1), q(0), q(0), q(1), h, q(-1)),
         (q(0), q(2), h, q(-2), qmul(q(-2), h), q(0), h))

    def state(j, s):
        return tuple(qadd(q(a), qmul(s, b)) for a, b in zip(base[j], w[j]))

    start = q(Fraction(1, 4))
    for j, word in enumerate(("++--0-+", "-+0++++", "-+-+--+")):
        for s in (q(0), start):
            x = state(j, s)
            signs = "".join("0+-"[qsign(qsub(a, b))] for a, b in zip(x, x[1:] + x[:1]))
            require(all(a == b or (a == "0" and s == q(0)) for a, b in zip(signs, word)),
                    "incompatible endpoint branches")
            target = state(j+1, s) if j < 2 else state(0, qmul(h, s))
            require(qframe(x) == target, "affine endpoint identity")
    x, s = state(0, start), start
    require(tuple(qmul(q(8), z) for z in x) ==
            (q(10), q(5, 1), q(-4), q(17, -1), q(16), q(16), q(20)), 'initial vector')
    require(cycle(base[0])[:2] == (0, 21), 'limiting cycle')
    for t in range(301):
        j = t % 3
        require(x == state(j, s) and x != state(j, q(0)), "residual at step " + str(t))
        if t in (123, 126):
            y = iterate(qframe, x, 3)
            delta = tuple(qsub(a, b) for a, b in zip(y, x))
            magnitudes = [v if qsign(v) >= 0 else qsub(q(0), v) for v in delta]
            tol = q(Fraction(1, 10**11))
            require(any(qsign(v) > 0 for v in magnitudes), 'false zero')
            require(all(qsign(qsub(v, tol)) < 0 for v in magnitudes) == (t == 126),
                    'tolerance crossing')
        if t < 300:
            x = qframe(x)
            if j == 2:
                s = qmul(h, s)
    print("PASS Q(sqrt(17)) 6 branch endpoints and 300 steps")


def rot(x, k):
    k %= len(x)
    return x[-k:] + x[:-k]


def step(x):
    # Keep the original oracle form independent of the split.
    return tuple(l - v + s + max(v-l, 0) - max(s-r, 0)
                 for l, v, r, s in zip(rot(x, 1), x, rot(x, -1), rot(x, -2)))


def frame(x):
    return rot(step(x), -1)


def iterate(f, x, n):
    for _ in range(n):
        x = f(x)
    return x


def independent(d, j):
    return [s for s in combinations(range(d), j)
            if all((i+1) % d not in s for i in s)]


def costs(x, sets):
    sums = [sum(x[i] for i in s) for s in sets]
    return min(sums), max(sums)


def cycle(x):
    den = lcm(*(Fraction(i).denominator for i in x))
    z = tuple(int(i*den) for i in x)
    mass = sum(z) - len(z)*min(z)
    bound = comb(mass + len(z) - 1, len(z) - 1)
    seen = {}
    while z not in seen:
        require(len(seen) < bound, 'simplex bound')
        seen[z] = len(seen)
        z = step(z)
    return seen[z], len(seen)-seen[z], z


def grid():
    count = 0
    for d in range(2, 9):
        families = [independent(d, j) for j in range(1, d//2+1)]
        for x in product((-1, 0, 1), repeat=d):
            y = step(x)
            split = tuple(min(a, b) + max(l-v, 0)
                          for a, b, l, v in zip(rot(x, -1), rot(x, -2), rot(x, 1), x))
            require(y == split and sum(x) == sum(y), x)
            for j, sets in enumerate(families, 1):
                lo, hi = costs(x, sets)
                low, high = costs(y, sets)
                require(lo <= low and (2*j != d or (lo, hi) == (low, high)), (x, j))
            _, period, z = cycle(x)
            require(any(iterate(step, z, k % period) in (rot(z, k), rot(z, -2*k))
                        for k in range((d+2)//3, d//2+1)), ('grid band', x))
            count += 1
    print('PASS signed ternary grid d=2..8,', count, 'states, Lyapunov and cycle band')


def witnesses():
    for d in range(3, 15):
        for j in range(1, (d+1)//2):
            sets = independent(d, j)
            up = (0,) + (1,)*(d-1) if j == 1 else (1, 1)
            down = (3, 1) if j == 1 else (2, 1, 1) if j == 2 else (1, 0, 0, 2, 1)
            for prefix, direction in [(up, 1), (down, -1)]:
                x = prefix + (0,)*(d-len(prefix))
                require(direction*(costs(step(x), sets)[1]-costs(x, sets)[1]) > 0, (x, j))
            if d >= 4:
                x = (0, 3, 2, 1) if d == 4 else (0, 0)+(1,)*(d-5)+(3, 2, 1)
                require(costs(step(x), sets)[0] > costs(x, sets)[0], (x, j))
    print('PASS strict L and two-way U witnesses where applicable d=3..14')


def pump(a, p, b, reservoir, e, h):
    require(0 < e <= a and b >= a+2*e and p >= 2*b and reservoir >= b
            and h >= a+b, 'pump domain')
    x = (a, p, b, reservoir, e, 0, h)
    delta = min(reservoir-b, 3*e)
    y = (b, p-b+e, 0, reservoir-e, a+e, a, h-a+b)
    z = (0, p-b+a+2*e, a, reservoir-2*e, b+e, b, h-a)
    w = (a, p+delta, b, reservoir-delta, e, 0, h)
    require(frame(x) == y and frame(y) == z and frame(z) == w, ('pump', x))
    return w


def siphon():
    for e in (Fraction(1, n) for n in (2, 3, 41, 1000, 10**60)):
        for r in (0, e, 2*e, 3*e, 1):
            pump(1, 4, 2, 2+r, e, 5)
        if e.denominator < 10**6:
            transient, _, _ = cycle((1, 4, 2, 3, e, 0, 5))
            require(transient == 3*((e.denominator+2)//3), e)
    raw = (13710269150706224, -23685355448065472, -21612335318591776,
           6451005100535066, -16922521958109582, -7653809937365120, -8399069783460803)
    z = iterate(frame, raw, 9)
    x = tuple(i-min(z) for i in z)
    require((x[3]-x[2], x[4]) == (31816844874962519, 17314041961077), 'gap and quantum')
    for n in range(614):
        a, p, b, reservoir, e, zero, h = x
        require(zero == 0 and (reservoir == b) == (n == 613), n)
        x = pump(a, p, b, reservoir, e, h)
    require(cycle(raw)[:2] == (1848, 21), 'dyadic replay')
    print('PASS siphon and dyadic replay 9 + 3*613 = 1848')


def strata():
    count = 0
    for k in range(1, 7):
        for sizes in product((2, 3), repeat=k):
            # Scale the unit interval by 8.
            x = tuple(z for r, m in enumerate(sizes) for z in
                      ((r+1,) + (7,)*(m-2) + (40+r,)))
            y = frame(x)
            for r, m in enumerate(sizes):
                i = sum(sizes[:r])
                require(y[i:i+m-1] == ((r+1) % k + 1,)*(m-1), (sizes, r))
            require(iterate(frame, y, k) == y, sizes)
            count += 1
    x = (0, 1, 3, 2, 4)
    require(frame(x) == (2, 2, 1, 0, 5) and frame(frame(x)) == x, x)
    x = (1, 1, 2, 0, 20, 5, 5, 8, 0, 30)
    require(iterate(frame, x, 4) == x, x)
    for d in range(2, 129, 2):
        x = tuple(i+offset for i in range(d//2) for offset in (100, 0))
        require(step(x) == rot(x, -1), d)
    print('PASS', count, 'block patterns and tie-free recurrence')


if __name__ == "__main__":
    contraction()
    witnesses()
    grid()
    siphon()
    strata()
