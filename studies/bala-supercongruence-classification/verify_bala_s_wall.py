"""Integer tests of the fixed central-binomial family. Print CSV with --csv."""
from fractions import Fraction as Q
from math import comb, prod
import sys

PRIMES = (5, 7, 11, 13, 17, 19, 23, 29, 31)
MS = range(-3, 6)
STEPS = range(1, 7)


def check(condition, evidence):
    if not condition:
        raise ArithmeticError(evidence)


def choose(a, b):
    if b < 0:
        return 0
    return comb(a, b) if a >= 0 else (-1)**b * comb(b-a-1, b)


def direct(N, m, s, c=-4, moving=False):
    return sum(c**(N-k)*comb(N, k)*choose(m*N+s*k, s*k)*comb((s if moving else 2)*k, k)
               for k in range(N+1))


def reflected(N, m, s):
    M = m*N
    for j in range(N+1):
        l = N-j
        if s == 1:
            yield (-1)**l*choose(M, j)*comb(2*j, j)*comb(2*l, l)
        else:
            # Integer coefficients of (1+4z)^(M-j-1/2), by convolution.
            odd = sum(4**(l-a)*choose(M-j, l-a)*(-1)**a*comb(2*a, a)
                      for a in range(l+1))
            yield choose(M, 2*j)*comb(2*j, j)*odd


def valuation(x, p):
    if x == 0:
        return 'inf'
    t = 0
    while x % p == 0:
        x //= p
        t += 1
    return t


def factorials(limit, p, modulus):
    # F[i] is i! with ALL p factors stripped. One modular inversion.
    F, V, units = [1], [0], [1]
    for i in range(1, limit+1):
        a, b = i, V[-1]
        while a % p == 0:
            a //= p
            b += 1
        units.append(a)
        V.append(b)
        F.append(F[-1]*a % modulus)
    I = [pow(F[-1], -1, modulus)]
    for i in range(limit, 0, -1):
        I.append(I[-1]*units[i] % modulus)
    I.reverse()
    check(I[0] == 1, 'unit inversion')
    return F, I, V


def batch(N, p, e):
    mod = p**e
    F, I, V = factorials(11*N, p, mod)
    powers = [p**a for a in range(e)] + [0]*(4*e+10)
    weight, vweight = [], []
    c = pow(-4, N, mod)
    invc = pow(-4, -1, mod)
    for k in range(N+1):
        weight.append(c*F[N]*I[N-k]*F[2*k]*I[k]**3 % mod)
        vweight.append(V[N]-V[N-k]+V[2*k]-3*V[k])
        c = c*invc % mod
    out = {}
    for s in STEPS:
        w = [weight[k]*I[s*k] % mod for k in range(N+1)]
        v = [vweight[k]-V[s*k] for k in range(N+1)]
        for m in MS:
            M = m*N
            if M >= 0:
                a = sum(w[k]*F[M+s*k]*powers[v[k]+V[M+s*k]-V[M]]
                        for k in range(N+1))
                out[m, s] = a*I[M] % mod
            else:
                t = -M-1
                a = sum((1-2*(s*k % 2))*w[k]*I[t-s*k]*powers[v[k]+V[t]-V[t-s*k]]
                        for k in range(min(N, t//s)+1))
                out[m, s] = a*F[t] % mod
    return out


def split_sum(N, m, s):
    # Exact fallback for cancellations beyond the modular precision.
    def interval(l, h):
        if h-l == 1:
            k = l
            a = (N-k)*2*(2*k+1)*prod(m*N+s*k+i for i in range(1, s+1))
            b = -4*(k+1)**2*prod(s*k+i for i in range(1, s+1))
            return a, b, b
        u = (h+l)//2
        a, b, d = interval(l, u)
        f, g, t = interval(u, h)
        return a*f, b*g, d*g+a*t
    _, b, t = interval(0, N+1)
    result, rem = divmod((-4)**N*t, b)
    check(rem == 0, 'split')
    return result


def obstruction(p, m, s, c):
    # Difference at m minus the one at 0, divided by p and reduced mod p.
    return sum((-1)**(k-1)*pow(k, -1, p)*c**(p-k)*comb(2*k, k)
               *(choose(m+s*k//p, s*k//p)-1) for k in range(1, (p+1)//2)) % p


def controls():
    count = 0
    for N in range(31):
        for m in MS:
            for s in (1, 2):
                a = direct(N, m, s)
                check(a == sum(reflected(N, m, s)) == split_sum(N, m, s), (N, m, s))
                count += 1
    check([direct(N, 2, 2) for N in range(6)] == [1, 8, 196, 5984, 202276, 7247008], 'OEIS')
    blocks = 0
    for p, r, n in [(5, 3, 1), (7, 2, 2), (11, 2, 1)]:
        N = n*p**r
        for m in (-2, -1, 0, 1, 2, 3):
            for s in (1, 2):
                T = list(reflected(N, m, s))
                old = list(reflected(N//p, m, s))
                mod = p**(3*r)
                check(all((T[p*j]-x) % mod == 0 for j, x in enumerate(old)), 'scaled')
                check(sum(x for j, x in enumerate(T) if j % p) % mod == 0, 'units')
                for a in range(1, r+1):
                    q = p**a
                    groups = {}
                    for j in range(1, N+1):
                        if j % p:
                            groups.setdefault(2*j//q, []).append(j)
                    for g in groups.values():
                        check(sum(pow(j*j, -1, q) for j in g) % q == 0, 'half')
                        check(len({j*j*T[j] % p**(3*r-a+1) for j in g}) == 1, 'weight')
                        blocks += 1
    print('reflection / splitting identities', count, 'half blocks', blocks)
    for s in (2, 3):
        hits = [c for c in range(-64, 65)
                if all((direct(5, m, s, c)-direct(1, m, s, c)) % 125 == 0 for m in MS)]
        print('s', s, 'base survivors at p=5 r=n=1 in [-64,64]', hits)
    for s in STEPS:
        roots = [c for c in range(5) if all((direct(5, m, s, c)-direct(1, m, s, c)
                                            -direct(5, 0, s, c)+direct(1, 0, s, c)) % 125 == 0
                                           for m in MS)]
        print('s', s, 'm-difference roots among 0..4 mod 125', roots)
    for moving in (False, True):
        c = Q(-27, 4)
        d = direct(5, 1, 3, c, moving)-direct(1, 1, 3, c, moving)
        print('c=-27/4, p=5 m=n=r=1, moving', moving, 'delta', d,
              'mod 125', d.numerator*pow(d.denominator, -1, 125) % 125)
        check(d.numerator % 125 != 0, 'deformation')
    for s in STEPS:
        d = direct(5, 1, s)-direct(1, 1, s)
        print('s', s, 'p=5 m=n=r=1 delta', d, 'mod 125', d % 125)


def main():
    csv = sys.argv[1:] == ['--csv']
    if csv:
        print('n,p,r,m,s,vp,delta_mod_p3r,leading_unit_mod_p')
    else:
        controls()
    totals = {}
    matched = 0
    for n, maxr in [(1, 3), (2, 2)]:
        for p in PRIMES:
            e = 3*maxr+5
            mod = p**e
            prev = batch(n, p, e)
            for r in range(1, maxr+1):
                N = n*p**r
                new = batch(N, p, e)
                for (m, s), value in new.items():
                    d = (value-prev[m, s]) % mod
                    if N <= 125:
                        check(value == direct(N, m, s) % mod, ('direct', n, p, r, m, s))
                        matched += 1
                    if d == 0:
                        if m == s == 1 and N % 2 == 1:
                            # antisymmetry under j -> N-j in the reflected expression
                            d = 0
                        else:
                            d = split_sum(N, m, s)-split_sum(N//p, m, s)
                            check(d % mod == 0, 'fallback')
                    t = valuation(d, p)
                    unit = 0 if d == 0 else d//p**t % p
                    residue = d % p**(3*r)
                    if n == r == 1:
                        check(d % p == 0 and d//p % p == obstruction(p, m, s, -4),
                              ('first digit', p, m, s))
                    if s in (1, 2):
                        check(residue == 0, ('tower', n, p, r, m, s))
                    a = totals.setdefault((n, s, r), [0, 0, {}])
                    a[0] += int(residue == 0)
                    a[1] += 1
                    a[2][t] = a[2].get(t, 0)+1
                    if csv:
                        print(n, p, r, m, s, t, residue, unit, sep=',')
                prev = new
    if not csv:
        for key, (ok, total, hist) in sorted(totals.items()):
            print('n,s,r', key, 'pass', ok, '/', total, 'vp', dict(sorted(hist.items(), key=lambda z: str(z[0]))))
        print('grid', sum(a[1] for a in totals.values()), 'direct matches', matched, 'PASS')


if __name__ == '__main__':
    main()
