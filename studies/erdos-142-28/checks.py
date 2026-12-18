"""Exact supporting calculations for the three estimates."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial, isqrt, lcm


def check(ok, reason):
    if not ok:
        raise AssertionError(reason)


def clebsch():
    def size(x, y):
        return len({i ^ j for i in x for j in y})

    def independent(k):
        return [s for s in combinations(range(16), k)
                if all((x ^ y).bit_count() in (2, 3) for x, y in combinations(s, 2))]

    a, b, c = map(independent, (4, 5, 6))
    return [len(a), len(b), len(c), min(size(x, x) for x in b),
            min(size(x, y) for x in b for y in a)]


def charge():
    # The last column is the maximum number of directions credited.
    # Size nine has the same credit ceiling as ten and is dominated.
    options = [(10, 10), (8, 24)] + [(a, 32-a-int(a == 7)) for a in range(1, 8)] + [(0, 31)]
    check(all(7*a+b <= 80 for a, b in options), "dual coefficient")
    best = 0
    for g in range(2):
        for h in range(24-3*g):
            states = {16*h: 32*g+16*h}
            for _ in range(32-g-h):
                nxt = {}
                for b, total in states.items():
                    for x, y in options:
                        nxt[b+y] = max(nxt.get(b+y, 0), total+x)
                states = nxt
            cost = max(0, (h-2*(6-g))//2)
            best = max([best] + [t for b, t in states.items() if b >= 496+cost])
    check(best == 450 and 32 + 21*16 + 10*8 == 448, "integer relaxation")
    return best


def sidon(p, offset=2):
    a = list(range(5*p)) + [4*p*i + offset*p + i*i % p for i in range(1, p+1)]
    check(len(set(a)) == len(a), "overlapping supports")
    r = [0]*(2*max(a)+1)
    for i in a:
        for j in a:
            r[i+j] += 1
    values = r[10*p-1:4*p*p+7*p]
    check(min(values) > 0 and max(values) <= 4, "Sidon interval")
    return [p, min(values), max(values), sum(values)]


def finite(p, e):
    check(all(p % i for i in range(2, isqrt(p)+1)), "nonprime")
    length = (p-1)//(1+e)
    gap = length-1-e
    check(gap > 0 and gap**2 > 4*(p-1), "short singleton run")
    return [p, e, length, lcm(*range(1, length+1)) // p**(2*(e+1))]


def transversals(p, s):
    n = p*(p-1)+s
    # Pick the first hit of each ordinary block. Fill the spare slots
    # with later hits of the same blocks or sites of the terminal piece.
    columns = [set(range(r, n, p)) for r in range(p)]
    edges = [set(range(a, a+p*d, d)) for d in range(2, p+1)
             for a in range(n-(p-1)*d)]
    for spare in range(s+1):
        total = rigid = 0
        for residues in product(range(p), repeat=p-1):
            if sum(y > x for x, y in zip(residues, residues[1:])) > spare:
                continue
            chosen = [i*p+r for i, r in enumerate(residues)]
            available = [x for i, j in enumerate(chosen) for x in range(j+1, (i+1)*p)]
            available.extend(range(n-s, n))
            for extra in combinations(available, spare):
                sites = sorted(chosen + list(extra))
                if n-sites[-1] > p or any(y-x > p for x, y in zip(sites, sites[1:])):
                    continue
                hit = set(sites)
                if all(not hit.isdisjoint(a) for a in edges):
                    total += 1
                    rigid += any(c <= hit for c in columns)
        if total:
            return [p, s, p-1+spare, total, rigid]
    raise AssertionError("missing minimum")


def estimates():
    def series(x, k):
        return sum(Q(x)**i/factorial(i) for i in range(k+1))

    check(series(5, 6) > 100 and series(Q(1024, 289), 9) > 34, "exponential tail")
    check(8-Q(640, 867)-Q(2809, 400)-Q(8, 34) == Q(1397, 346800), "limsup")
    check(Q(1, 4096)+Q(9, 64)+Q(1, 100) < Q(5, 32), "lost sums")
    check(Q(5, 4)+Q(3, 1000)+Q(45, 128) < Q(7, 4), "centred estimate")
    check(80*(Q(1, 2**22)+Q(1, 2**14)) < Q(1, 200), "binary path loss")
    check(2**255 > 2**63 * 256**9 and 257**9 < 2*256**9, "growth induction")
    check(Q(27, 16)**2 > 2 and Q(1, 6)**2*(1-Q(4, 6)) == Q(1, 108), "integral")
    for n in (2**255+1, 2**256, 2**256+1, 2**521-1):
        k = (n-1).bit_length()
        degree = 12*k+72
        q = 2*degree+2
        e = n//(2**22*k*k)
        j = (n//(2**14*k)).bit_length()-1
        m = 2**j
        failed = 3*q*(j*e+m-1)
        h = max(1, m*failed//(n-1))
        check(200*failed < n-1 and 200*h <= m and m-h > e+2, "path budget")
        check(m**3 > n*n*(4*degree)**3, "interpolation gap")
        check(96*h < m//2 and 10*(e+1)*k <= m//2-1, "trimming and divisor budget")
    # A matched negative control. Replacing the hit in column zero
    # leaves a progression of step p.
    for p in (5, 7, 11):
        for s in (1, 2):
            n = p*(p-1)+s
            short = set(range(p-1, n, p))
            good = short | set(range(s))
            bad = short | set(range(1, s+1))
            def hits(z):
                return all(any(a+i*d in z for i in range(p))
                           for d in range(1, p+1) for a in range(n-(p-1)*d))
            check(len(good) == len(bad) and hits(good) and not hits(bad), "column swap")


def verify():
    estimates()
    return dict(clebsch=clebsch(), sidon=[sidon(p) for p in (3, 5, 7, 11, 17, 31, 61)],
                finite=[finite(p, e) for p, e in ((101, 3), (173, 3), (1009, 7), (10007, 22))],
                transversal=[transversals(p, s) for p, s in ((5, 0), (5, 1), (5, 2), (7, 0), (7, 1))])
