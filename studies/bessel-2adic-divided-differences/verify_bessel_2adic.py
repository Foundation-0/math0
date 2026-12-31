from fractions import Fraction
from itertools import product

def check(ok, data):
    if not ok:
        raise ArithmeticError(data)

def tri(i):
    return i*(i+1)//2

def evaluate(c, u, v, w, x):
    p, s, d, a = 1, 0, 0, 1
    f = g = h = 0
    for i, b in enumerate(c):
        t = tri(i)
        p, s, d = (u-t)*p, p+(v-t)*s, s+(w-t)*d
        f += b*a*p
        g += b*a*s
        h += b*a*d
        a *= x
    return f, g, h

def guards(c):
    a, b, d, e, f, g, h = c[:7]
    return (a%4 == b%4, b%2 == 1, d%4 == 2, (b+e)%4 == 0,
            f%4 == 2, g%2 == 0, h%2 == 0)

def law(c, u, v, w, x):
    _, g, h = evaluate(c, u, v, w, x)
    return (g-x+1)%4 == 0 and h%4 == 2

base = (1, 1, 2, 3, 2, 2, 0)
rows = [(a, b, d, x) for a, b, d in product(range(4), repeat=3)
        if a%2 == b%2 == d%2 for x in (1, 3)]
good = []
for c in product(range(4), repeat=7):
    ok = all(law(c, *r) for r in rows)
    check(ok == all(guards(c)), c)
    if ok:
        good.append(c)
check(len(good) == 8 and len(rows) == 32, good)
print("coefficient vectors", 4**7, "accepted", len(good))

for i in range(7):
    c = list(base)
    c[i] += 1
    if i == 1:
        c = [0, 0, 2, 0, 2, 2, 0]
    r = (1, 3, 1, 1) if i < 6 else (0, 2, 0, 1)
    check(guards(c) == tuple(j != i for j in range(7)), c)
    check(not law(c, *r), (i, r))
for r in ((0, 1, 1, 1), (0, 0, 1, 1), (0, 0, 0, 2)):
    check(not law(base, *r), r)
check(all(evaluate(base, 0, 2*z, 0, 1)[1]%4 != 2 for z in range(256)),
      "wrong target")
print("negative controls rejected", 11)

tests = 0
for i in range(4096):
    n = 7 + i%90
    c = good[i%8] + tuple((-1)**j*(i+3*j**3) for j in range(7, n))
    u = (-1)**i * (i**3 + 7)
    v = u + (2*i+1)*2**(1+i%23)
    w = u - (4*i+3)*2**(1+i%31)
    x = 2*i-4095
    f, g, h = evaluate(c, u, v, w, x)
    fv = evaluate(c, v, v, v, x)[0]
    gw = evaluate(c, u, w, w, x)[1]
    check(f-fv == (u-v)*g and g-gw == (v-w)*h, i)
    check((g-x+1)%4 == 0 and h%4 == 2, i)
    tests += 1
print("large signed triples", tests)

fib = 0
for i in range(16):
    c = good[i%8] + tuple(i-j**2 for j in range(8, 9+2*i))
    x, u = 2*i-15, 1-i*i
    vals = [evaluate(c, u, u+2*z, u, x)[1] for z in range(1024)]
    for k in range(11):
        m = 2**k
        ys = [(a-x+1)//4 % m for a in vals]
        check(len(set(ys[:m])) == m, (i, k))
        check(all(y == ys[z%m] for z, y in enumerate(ys)), (i, k))
        fib += m
print("target classes through k=10", fib)

def residue(q, a):
    return q.denominator%2 == 1 and (q.numerator-a*q.denominator)%4 == 0

count = extra = 0
for x in range(-16, 17):
    if x == 0:
        continue
    b = [1, 1+2*x]
    for j in range(1, 256):
        b.append(b[-2]+(4*j+2)*x*b[-1])
    for j in range(257):
        term = total = 1
        for k in range(1, j+1):
            term, rem = divmod(term*(j-k+1)*(j+k)*x, k)
            check(rem == 0, (x, j, k))
            total += term
        check(b[j] == total, (x, j))
    for i in range(253):
        for j, k in ((i+1, i+2), (i+3, i+4)):
            u, v, w = tri(i), tri(j), tri(k)
            det = (b[i]-b[j])*(u-w)-(b[i]-b[k])*(u-v)
            q = Fraction(det, (u-v)*(u-w)*(v-w))
            scale = 2*x*x if x%2 == 0 else (4 if u%2 == v%2 == w%2 else 2)
            unit = q/scale
            check(unit.numerator%2 == unit.denominator%2 == 1, (x, i, j,k))
            extra += 1
    if x%2 == 0:
        continue
    for p in (0, 1):
        indices = [j for j in range(257) if tri(j)%2 == p]
        for pos, a in enumerate(indices):
            for gap in (1, 2, 4, 8, 16, 32, 64):
                if pos+gap+1 >= len(indices):
                    continue
                d, e = indices[pos+gap:pos+gap+2]
                g = Fraction(b[a]-b[d], 2*x*(tri(a)-tri(d)))
                h = Fraction(b[a]-b[e], 2*x*(tri(a)-tri(e)))
                check(residue(g, x-1) and residue(h, x-1), (a, d, e, x))
                check(residue((g-h)/(tri(d)-tri(e)), 2), (a, d, e, x))
                count += 1
print("Bessel triples", count, "determinants", extra)
print("PASS")
