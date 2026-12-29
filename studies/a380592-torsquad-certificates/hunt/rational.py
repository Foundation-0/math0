"""Square-class search on rational models and their quadratic twists."""

from families import K, F, cyclic, extra, centered, sq, isqrt, lift
import subprocess


def valuations(n):
    n = abs(n)
    p = 2
    while p * p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            yield p, e
        p += 1
    if n > 1:
        yield n, 1


def model(m, x):
    if m == 16:
        E = cyclic(m, x)[0]
        h, a, b = centered(E, 16)
        A = isqrt((a * a / b).a.numerator)
        if not sq(a / A):
            A = -A
        if not sq(a / A):
            raise ValueError("scale")
        r = a / A
    else:
        E = extra(m, x)[0]
        h, a, b = (
            (K(), E[1], E[3]) if m == 44 else centered(E, m % 100 if m != 36 else 6)
        )
        scale = 1
        for p, e in valuations(a.a.denominator * b.a.denominator):
            j = 0
            while (
                a.a.denominator % (p ** (2 * j + 1)) == 0
                or b.a.denominator % (p ** (4 * j + 1)) == 0
            ):
                j += 1
            scale *= p**j
        r = K(F(1, scale * scale))
    A, B = a / r, b / r**2
    if A.b or B.b or A.a.denominator != 1 or B.a.denominator != 1:
        raise ValueError("integrality")
    return E, h, r, int(A.a), int(B.a)


def quartics(A, B, D, scale, binary, cap):
    S = [1] if D > 0 else [-1]
    for p, _ in valuations(B * D):
        S += [x * p for x in S if abs(x * p) <= cap]
    if A * A > 4 * B and (B < 0 or A * D > 0):
        S += [-x for x in S]
    jobs = []
    for i, s in enumerate(S):
        U = min(cap, isqrt(max(abs(A), isqrt(abs(B))) // abs(s)) * scale + 512)
        jobs.append(f"{i} {U} {scale} {D * s**3} {A * D * s * s} {B * D * s}")
    out = subprocess.check_output([binary], input="\n".join(jobs) + "\n", text=True)
    for line in out.splitlines():
        i, t, v = map(int, line.split())
        yield S[i] * F(t, v) ** 2


def rational_points(m, x, binary, scale=12, cap=100000):
    E, h, r, A, B = model(m, x)
    for D in [1, K.d]:
        for X in quartics(A, B, D, scale, binary, cap):
            yield [z.dump() for z in lift(E, h + r * X)]
