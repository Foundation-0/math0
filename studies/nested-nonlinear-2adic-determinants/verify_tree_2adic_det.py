from fractions import Fraction
from random import Random

def v(x):
    if not x:
        raise ValueError("zero")
    return (x & -x).bit_length() - 1

def check(ok, data):
    if not ok:
        raise ArithmeticError(data)

def step(x, p):
    y = 0
    for c in p:
        y = y*x+c
    return x+4*(1+x+x*x+2*y)

def D(t, x, m):
    a, b = t
    if isinstance(a, int):
        y = x
        for _ in range(a):
            y = step(y, b)
            if m:
                y %= m
        return y-x
    return D(a, x+D(b, x, m), m)-D(a, x, m)

def cost(t):
    a, b = t
    return 2+v(a) if isinstance(a, int) else cost(a)+cost(b)

def det(f, a, b, c):
    u = f(a)
    return (b-a)*(f(c)-u)-(c-a)*(f(b)-u)

def test(t, a, b, c, bits=0, expected=None):
    V = (b-a)*(c-a)*(c-b)
    e = cost(t)+v(V)
    if expected is not None:
        check(e == expected, (e, expected))
    check(not bits or bits > e, e)
    d = det(lambda x: D(t, x, (1 << bits) if bits else 0), a, b, c)
    check(v(d) == e, (t, a, b, c, e, d))
    if not bits:
        q = Fraction(d, V << cost(t))
        check(q.denominator == 1 and q.numerator % 2, t)

def run(seed):
    r = Random(seed)
    def poly():
        return [r.randrange(-5, 6) for _ in range(r.randrange(5))]
    def tree(k):
        if k == 1:
            return r.randrange(1, 34), poly()
        j = r.randrange(1, k)
        return tree(j), tree(k-j)
    for n in range(1, 8):
        for p in ([], [-1, 2], [1, 0, -2, 1]):
            test((n, p), -3, 1, 9)
    for _ in range(50):
        a, b, c = r.sample(range(-32, 33), 3)
        l, q, s = [(1, poly()) for _ in range(3)]
        for t in ((l, (q, s)), ((l, q), s)):
            test(t, a, b, c)
        test(tree(8), a, b, c, 128)
        p, x = poly(), [a]
        for i in range(64):
            x.append(step(x[-1], p) % (1 << 128))
        i, j, k = sorted(r.sample(range(65), 3))
        t = tree(5)
        e = cost(t)+6+v((j-i)*(k-i)*(k-j))
        test(t, x[i], x[j], x[k], 128, e)
    def small(x):
        return x+2*(1+x+x*x)
    for a in range(0, 8, 2):
        for f, e in ((lambda x: small(small(x))-x, 2),
                     (lambda x: 4*(1+x+x**3), 2),
                     (lambda x: 4*(step(x, [])**2-x*x), 4)):
            d = det(f, a, a+2, a+4)
            check(d != 0 and v(d) > e+4, (a, d))
    print(seed, "221 positive, 12 negative PASS")

for seed in range(4):
    run(seed)
