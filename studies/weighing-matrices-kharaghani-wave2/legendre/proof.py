"""Check the finite steps in NOTES.md with integer arithmetic only."""
from itertools import combinations, product
from math import gcd
from pathlib import Path


def require(ok):
    if not ok:
        raise ArithmeticError("Legendre proof condition failed")


def convolution(a, b):
    n = len(a)
    require(n == len(b))
    return [sum(x*b[(i-j) % n] for j, x in enumerate(a)) for i in range(n)]


def norm(a):
    return convolution(a, a[:1]+a[:0:-1])


def generated(d, g):
    require(gcd(d, g) == 1)
    return {pow(g, j, d) for j in range(1, d+1)}


def factors(d):
    require(d > 0)
    p = 2
    while p*p <= d:
        if d % p == 0:
            yield p
            while d % p == 0:
                d //= p
        p += 1
    if d > 1:
        yield d


def powers_ok(d, g, denominator):
    primes = set(factors(denominator))
    for p in primes:
        require(g in generated(d, p))
    return primes


def inverse(c, blocks):
    """Integer elimination in the orbit basis. Check every product coefficient."""
    n = len(c)
    a = [[sum(c[(s[0]-i) % n] for i in t) for t in blocks] + [int(s[0] == 0)]
         for s in blocks]
    for i in range(len(a)):
        if not a[i][i]:
            j = next(h for h in range(i+1, len(a)) if a[h][i])
            a[i], a[j] = a[j], a[i]
        for j in range(len(a)):
            if j != i and a[j][i]:
                row = [x*a[i][i]-y*a[j][i] for x, y in zip(a[j], a[i])]
                d = gcd(*row)
                a[j] = [z//d for z in row]
    den = 1
    for j, row in enumerate(a):
        den = den*abs(row[j])//gcd(den, row[j])
    out = [0]*n
    for j, block in enumerate(blocks):
        for i in block:
            out[i] = a[j][-1]*den//a[j][j]
    require(den > 0 and convolution(c, out) == [den]+[0]*(n-1))
    return den


def order_eleven():
    n, k, g = 115, 57, 6
    qr = {j*j % 23 for j in range(1, 23)}
    require(g % 5 == 1 and generated(23, g) == qr and len(qr) == 11)
    orbits = [sorted(i for i in range(n) if i % 5 == j and i % 23 in s)
              for s in ({0}, qr, set(range(1, 23))-qr) for j in range(5)]
    # One coordinate t of a possible length-5 quotient, by Cauchy-Schwarz.
    small = [t for t in (0, 1, 11, 12, 22, 23)
             if 5*(4*t*t+(k-t)**2)+4*k*k <= 20*(23*56+58)]
    require(small == [11, 12])
    require(2*(3*11**2+2*12**2) != 23*56+58)
    # If all five choose the same coset, the length-23 norm is too large.
    require((2*2+11*25)*23+k*k > (5*56+58)*23)
    primes, count = set(), 0
    for h in [1, 2]:
        for s in combinations(range(5), h):
            x = [int((j % 5 in (0, 1)) if j % 23 == 0
                     else (j % 5 in s) == (j % 23 in qr)) for j in range(n)]
            require(sum(x) == k and all(x[i*g % n] == a for i, a in enumerate(x)))
            c = [56+58*(j == 0)-t for j, t in enumerate(norm(x))]
            den = inverse(c, orbits)
            primes |= powers_ok(n, g, den)
            count += 1
    require(count == 15)
    return count, sorted(primes)


def order_seven():
    # One length-145 row with an order-seven multiplier forces this norm.
    choices = [t for t in range(30) if t % 7 < 2]
    rows = {tuple(sorted(x)) for x in product(choices, repeat=5)
            if sum(x) == 72 and 5*sum(t*t for t in x)+72**2 <= 5*2132}
    require(rows == {(14, 14, 14, 15, 15)})
    possible = [t for t in range(30) if 4*t*t+(72-t)**2 <= 4*1094]
    count = 0
    for prefix in product(possible, repeat=4):
        y = prefix+(72-sum(prefix),)
        if y[4] in possible and sum(t*t for t in y) == 1094:
            count += 1
            require(sum(t*y[i-1] for i, t in enumerate(y)) not in (1022, 1023))
    require(count == 720)
    return count


def constant_profile():
    # a is the nonprincipal power of the support-count quotient.
    def splits(n, d):
        k = n//2
        return [(a, k+1-a) for a in range(k*k % d, (k+1)//2+1, d)]

    forced = [(145, 29), (159, 53), (177, 59), (185, 37), (187, 17)]
    for n, d in forced:
        require(n % d == 0 and list(factors(d)) == [d])
        for pair in splits(n, d):
            require(any(a % (p*p) and d-1 in generated(d, p)
                        for a in pair for p in factors(a)))
    # On 23 points every constant-profile row for these n is a translate
    # of (z, u on squares, v on nonsquares).
    for n in [115, 161]:
        k, m = n//2, n//23
        require(len(generated(23, 2)) == 11)
        levels = {a for pair in splits(n, 23) for a in pair}
        for a in levels:
            powers_ok(23, 2, a*k*k)
        alternatives = {}
        for u in range(m+1):
            for v in range(m+1):
                z = k-11*(u+v)
                a, rem = divmod(23*(z*z+11*(u*u+v*v))-k*k, 22)
                if 0 <= z <= m and not rem and a in levels:
                    alternatives.setdefault(a, set()).add((z, min(u, v), max(u, v)))
        require(set(alternatives) == {6, 52})
        if n == 161:
            require(not any(a in alternatives and b in alternatives for a, b in splits(n, 23)))
        else:
            require(alternatives == {6: {(2, 2, 3)}, 52: {(2, 1, 4)}})
            # Under g=24, the central 5-coordinate count of each row is 11.
            # Other two counts occur twice each. Their sum must be 23.
            norms = {11**2+2*t*t+2*(23-t)**2 for t in range(24)}
            require(not any(1346-e in norms for e in norms))
    return len(forced)+1


def symmetric():
    # The prime Gaussian norm lemma forces a constant off-origin count.
    for n, d in [(145, 29), (177, 59)]:
        p = n//2+1
        require(n % d == 0 and p % 4 == 1 and list(factors(p)) == [p])
        require(len(generated(d, p)) == d-1)
        require(not any(0 <= n//2-(d-1)*t <= n//d for t in range(n//d+1)))
    # Characteristic three in the projection onto 37 coordinates.
    require(pow(3, 9, 37) == 36 and 93 % 3 == 0 and 93 % 9 != 0)
    # Full inversion at 169 forces a union of doubling orbits of size 84.
    possibles, seen = {0}, {0}
    for j in range(1, 169):
        if j not in seen:
            orbit = {x*j % 169 for x in generated(169, 2)}
            seen |= orbit
            possibles |= {x+len(orbit) for x in possibles}
    require(84 not in possibles)
    # Two successive parity restrictions at 175.
    for d in (25, 35):
        m, s = 175//d, (87-d)//2
        b = (86*m-2*d-8*s)//4
        require(4*b == 86*m-2*d-8*s and b % 2 == 0)
        states = {(z, z*z) for z in range(m+1) if z % 4 == 1+2*(s % 2)}
        for _ in range(d//2):
            states = {(u+2*t, e+2*t*t) for u, e in states for t in range(m+1)
                      if t % 4 == 1+2*((b//2) % 2)}
        norms = {e for u, e in states if u == 87}
        require(not any(88+86*m-e in norms for e in norms))
    return 6


def prime_square():
    for n, p in [(169, 13), (175, 5)]:
        d, k = n//p, n//2
        g = d+1
        require(n % (p*p) == 0 and len(generated(n, g)) == p)
        constant = sum(i % p != 0 for i in range(d))
        require(constant*p*p+d > 2*n+2-2*p)


def order_five_quotient():
    # Invariant length-25 counts under x -> 6x force four entries of the
    # length-5 projection to be multiples of five.
    require(generated(25, 6) == {1, 6, 11, 16, 21})
    candidates = []
    for tail in product(range(0, 36, 5), repeat=4):
        x = (87-sum(tail),)+tail
        if 0 <= x[0] <= 35 and 5*sum(z*z for z in x)+87**2 <= 5*3098:
            candidates.append(norm(x))
    require(len(candidates) == 14)
    for v in candidates:
        require([3098-v[0]]+[3010-y for y in v[1:]] not in candidates)


def check_log(name, log):
    here = Path(__file__).resolve().parent
    jobs = (here/name).read_text().splitlines()
    lines = (here/log).read_text().splitlines()
    require(len(jobs) == len(lines))
    count = moves = 0
    for job, line in zip(jobs, lines):
        n, d, g, q, limit, trials, steps = map(int, job.split())
        parts = line.split()
        require(list(map(int, parts[:4])) == [n, d, g, q])
        leaves, hits, walks, evaluations = map(int, parts[4:8])
        require(0 <= hits <= min(leaves, limit) and 0 <= walks <= trials)
        require(0 <= evaluations <= walks*steps*96)
        if not walks:
            require(parts[8:] == ['empty'])
            continue
        count += 1
        moves += evaluations
        require(len(parts) == 11)
        rows, projections = [], []
        for word in parts[9:]:
            require(len(word) == n and set(word) == set('+-'))
            v = [int(c == '-') for c in word]
            require(sum(v) == n//2 and all(x == v[i*g % n] for i, x in enumerate(v)))
            w = [sum(v[i::d]) for i in range(d)]
            require(all(x == w[i*q % d] for i, x in enumerate(w)))
            rows.append(norm(v))
            projections.append(norm(w))
        require(all(x+y == (n//d)*(n//2-1)+(n//2+1)*(j == 0)
                    for j, (x, y) in enumerate(zip(*projections))))
        seen, energy = {0}, 0
        for j in range(1, n):
            if j in seen:
                continue
            seen |= {sign*t*j % n for t in generated(n, g) for sign in (1, -1)}
            energy += (rows[0][j]+rows[1][j]+1-n//2)**2
        require(energy == int(parts[8]))
    return count, moves


def verify():
    rows, primes = order_eleven()
    flat = constant_profile()
    even = symmetric()
    prime_square()
    order_five_quotient()
    starts, moves = check_log("jobs.txt", "search.txt")
    return dict(order11_cases=rows, order7_partners=order_seven(), primes=primes, flat=flat, symmetric=even,
                prime_square=2, lifted=starts, evaluations=moves)


if __name__ == "__main__":
    print(verify())
