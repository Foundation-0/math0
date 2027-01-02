"""Isolated, deterministic integer oracle for mirror-prime structural theorems. No project imports."""
import argparse
import collections
from fractions import Fraction
import hashlib
import itertools
import math
from pathlib import Path


TALLY = collections.Counter()


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)
    TALLY["checks"] += 1


def trap(rejected, label):
    if not rejected:
        raise ArithmeticError("negative control escaped " + label)
    TALLY["traps"] += 1


def primes_upto(n):
    flags = bytearray([1]) * (n + 1)
    flags[:2] = bytes(2)
    for p in range(2, math.isqrt(n) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((n - p*p)//p + 1)
    return [p for p in range(2, n+1) if flags[p]]


def trial_prime(n):
    return n == 2 or (n > 2 and n % 2 and all(n % j for j in range(3, math.isqrt(n)+1, 2)))


def digest(data):
    return hashlib.sha256(data.encode("ascii")).hexdigest()



def face_values(b, a, positions):
    x, y = (sum(b**j for j in js) for js in (positions, [a-i for i in positions]))
    lo, hi = 1 + b**a, b**(a+1) - 1
    return lo+x, lo+y, hi-x, hi-y


def face_score(values, p=5):
    # Count complete unit quartets lying in the specified first face.
    if any(v % 8 not in (1, 7) or v % 3 == 0 or v % p == 0 for v in values):
        return 0
    return len({(v % 12 in (1, 11), pow(v, (p-1)//2, p)) for v in values})


def face_support(b, modulus):
    """Unit-part sumsets through saturation, including their exact period."""
    m = modulus
    while (d := math.gcd(m, b)) > 1:
        m //= d
    g = math.gcd(m, b-1)
    h = math.gcd(m, (b-1)**2 * (b+1))
    period = math.lcm(g, h // math.gcd(h, b+1))
    powers = [1 % m]
    while powers[-1] * b % m != powers[0]:
        powers.append(powers[-1] * b % m)
    cols = [(x, powers[-i]) for i, x in enumerate(powers)]
    layers = [{(0, 0)}]
    while len(layers[-1]) < m*m//(g*h):
        n = len(layers)
        check(n <= m//g + m//h - 2, 'face saturation bound')
        layers.append({((x+r) % m, (y+s) % m)
                       for x, y in layers[-1] for r, s in cols})
        check(all((x-n) % g == 0 and (x+b*y-(b+1)*n) % h == 0
                  for x, y in layers[-1]), 'face lattice containment')
    check(len(layers[-1]) == m*m//(g*h), 'face lattice equality')
    check(next(t for t in range(1, m+1) if t % g == 0 and
               (b+1)*t % h == 0) == period, 'face coset order')
    return m, period, layers


def face_rule(b):
    # Each tuple gives a lower bound on n, period, and successful residues.
    if b % 30 == 8:
        return 1, 1, (0,)
    if b % 30 == 2:
        return 3, 1, (0,)  # plus n=1
    for bases, start, period, hits in (
        ((7, 103), 1, 6, (5,)),
        ((17, 33, 57, 113), 1, 8, (7,)),
        ((22, 28, 52, 58, 82, 88, 112, 118), 1, 3, (2,)),
        ((26, 56, 86, 116), 1, 5, (1, 2)),
        ((31,), 1, 30, (11, 17)),
        ((41,), 1, 40, (7, 31)),
        ((53, 93, 117), 5, 4, (1,)),
        ((63, 87), 1, 2, (1,)),
        ((77,), 9, 4, (1,)),
        ((111,), 1, 10, (1, 7)),
    ):
        if b % 120 in bases:
            return start, period, hits
    return 1, 1, ()


def face_census():
    classes = collections.Counter()
    for b in range(2, 122):
        m, period, layers = face_support(b, 120)
        s = len(layers)-1
        start, step, hits = face_rule(b)
        # Direct mod-120 pairs lift j and -j past 2.
        powers = [pow(b, 4+j, 120) for j in range(4)]
        cols = [(x, powers[-i]) for i, x in enumerate(powers)]
        states = {(0, 0)}
        table = []
        for n in range(1, max(4, s, start)+math.lcm(step, period)):
            states = {((x+r) % 120, (y+t) % 120)
                      for x, y in states for r, t in cols}
            v = max(0, n-s)
            reduced = {((x-v) % m, (y-v) % m) for x, y in states}
            check(reduced == layers[min(n, s)] and len(reduced) == len(states),
                  'face unit-part reduction')
            scores = []
            for z in powers:
                lo, hi = 1+z, b*z-1
                scores.append(max(face_score((lo+x, lo+z*y, hi-x, hi-z*y))
                                  for x, y in states))
            if b == 2:
                correct = [(0, 0, 2, 4), (2, 2, 2, 3), (2, 3, 2, 4), (2, 4, 2, 4)]
                check(tuple(scores) == correct[min(n, 4)-1], 'binary floor table')
            works = max(scores) == 4
            check(works == ((n >= start and n % step in hits) or
                            (n == 1 and b % 30 == 2)), 'all-radix face census')
            table.append(works)
        tail = table[-period:]
        classes['all' if all(table) else 'single' if all(tail) else
                'mixed' if any(tail) else 'none'] += 1
    check(classes == {'all': 4, 'single': 4, 'mixed': 27, 'none': 85},
          'face radix classes')


def run_face():
    face_census()
    targets = {1: {(-2, -2), (-1, 1), (1, -1), (2, 2)},
               3: {(-2, 2), (-1, 0), (0, 1), (1, -1)}}
    for a, expected in targets.items():
        z = pow(2, a, 5)
        good = {t for t in range(5) if t * (1-t) % 5 in (2, 3)}
        inv = pow(3*z, -1, 5)
        found = {(x, y) for x, y in itertools.product(range(-2, 3), repeat=2)
                 if all((1+z+t)*inv % 5 in good
                        for t in (x+2*y, (2-a)*(y+2*x)))}
        check(good == {2, 4} and found == expected, 'face target pairs')
    counts = collections.Counter()
    for a, j, k in itertools.product(range(4), repeat=3):
        score = face_score(face_values(2, 16+a, (4+j, 8+k)))
        counts[score] += 1
    check(counts == {0: 51, 1: 1, 2: 10, 3: 2}, 'binary four-bit census')
    check([face_score(face_values(2, a, (1, 2))) for a in range(3, 9)] ==
          [0, 0, 0, 3, 0, 0], 'unguarded two-bit edges')
    trap(face_score(face_values(2, 8, (1, 2, 3))) == 4, 'unguarded even floor')
    for a, bits in ((19, (9,)), (27, (3, 9, 10)), (17, (4, 6, 9, 10))):
        values = face_values(2, a, bits)
        check(face_score(values) == 4 and
              all(all(v % j for j in range(2, math.isqrt(v)+1)) for v in values),
              'four-prime face witness')
    trap(face_score(face_values(2, 27, (3, 9, 10))) == 4, 'weight-three uniqueness')
    mimic = face_values(2, 27, (9,))
    trap(face_score(mimic) == 4 and all(1 < d < v and v % d == 0
         for d, v in zip((6079, 11, 7, 7), mimic)), 'face implies primes')
    # B^2 = -1 at p. Enumerate through two successful consecutive weights.
    for b, p, expected in ((2, 5, (3, 5, 6)), (8, 5, (3, 4)),
                           (38, 17, (4, 5)), (128, 113, (5, 6)),
                           (62, 769, (4, 6, 7))):
        check(b % 6 == 2 and (b*b+1) % p == 0 and
              all(p % j for j in range(2, math.isqrt(p)+1)), 'face conductor')
        active = []
        for n in range(1, max(expected)-1):
            if any(face_score(face_values(b, 4*n+8+a,
                         [4*(1+i)+j for i, j in enumerate(js)]), p) == 4
                   for a in range(4)
                   for js in itertools.combinations_with_replacement(range(4), n)):
                active.append(n+2)
        check(tuple(active) == expected, 'face parity tail starts')
    print('Face M=120  never=85  mixed=27  only_w4_blocked=4  all=4')



def cy_direct_sign(F, k):
    """Enumerate all rotations of sign words. The two counts have product +1, -1."""
    counts = [0, 0]
    for eps in itertools.product((1, -1), repeat=k):
        if -1 not in eps:
            continue
        row = eps * 2
        for i in range(k):
            term = value = 1
            for j in range(i, i + k):
                term *= row[j]
                value += term
            if value % F == 0:
                break
        else:
            counts[math.prod(eps) < 0] += 1
    return tuple(counts)


def cy_path(F, bound):
    """Twisted path traces, with a separate Chebyshev recurrence check."""
    power = [[int(i == j) for j in range(F)] for i in range(F)]
    traces = []
    for _ in range(bound + 1):
        traces.append(sum(power[i][F - 1 - i] for i in range(F)))
        power = [[(row[j - 1] if j else 0) + (row[j + 1] if j + 1 < F else 0)
                  for j in range(F)] for row in power]
    prev, curr = [1], [0, 1]
    for _ in range(2, F + 1):
        prev, curr = curr, [a - b for a, b in zip([0] + curr, prev + [0, 0])]
    for offset in range(len(traces) - F):
        check(sum(c * traces[offset + j] for j, c in enumerate(curr)) == 0,
              "path characteristic recurrence")
    return traces


def cy_joint(B, r, bound, stride=1):
    """Count k=1..bound by the transfer operator. Restrict gaps to multiples of stride."""
    D = 1 << (r + 1)
    fs = [B ** (1 << i) + 1 for i in range(r + 1)]
    Q = math.lcm(*fs)
    alphabet = [pow(B, j, Q) for j in range(0, D, stride)]
    live = [all(u % f for f in fs) for u in range(Q)]
    counts = [0] * (bound + 1)
    for z in alphabet:
        zx = [(z * x) % Q for x in alphabet]
        for T in range(Q):
            if not live[(T + z) % Q]:
                continue
            ways = {1: 1}
            for k in range(1, bound + 1):
                counts[k] += ways.get(T, 0)
                if k == bound:
                    break
                new = collections.defaultdict(int)
                for s, count in ways.items():
                    y = T + (z - 1) * s
                    for x, h in zip(alphabet, zx):
                        if live[(y + h) % Q]:
                            new[(s + x) % Q] += count
                ways = new
    return counts


def cy_direct_gap(B, r, k):
    """Direct integer rotations, zero gap class represented by D."""
    D = 1 << (r + 1)
    fs = [B ** (1 << i) + 1 for i in range(r + 1)]
    total = odd = 0
    for gaps in itertools.product(range(1, D + 1), repeat=k):
        for j in range(k):
            n = 1
            for g in reversed(gaps[j:] + gaps[:j]):
                n = B ** g * n + 1
            if any(n % f == 0 for f in fs):
                break
        else:
            total += 1
            odd += any(g % 2 for g in gaps)
    return total, odd


def cy_witness(q, k):
    mods = []
    t = q
    while t <= q * k:
        mods.append(t + 1)
        t *= t
    return next((x for x in range(1, k)
                 if all((k + (q - 1) * x + u) % f
                        for u in (1, q) for f in mods)), None)


def run_cyclic():
    for F in (3, 4, 5, 6, 7, 9, 17):
        traces = cy_path(F, 40)
        for n in range(1, 21):
            if F in (3, 5):
                check(traces[2 * n] == 2 * (2 ** n if F == 3 else 3 ** n - 1),
                      "closed twisted trace")
        for k in range(2, 13):
            pos = sum(math.comb(k - 1, h) for h in range(1, k)
                      if (k - 2 * h + 1) % F and (k - 2 * h - 1) % F)
            neg = traces[k] // 2 if F % 2 else (0 if k % 2 else 2 ** (k - 1))
            check(cy_direct_sign(F, k) == (pos, neg), "signed path law")
            integer = (2 ** (k - 1) - 1 - math.comb(k, k // 2) if k % 2
                       else 2 ** k - 1)
            first = (2 * F if F % 2 else F) if k % 2 else (F if F % 2 else k)
            check((integer == pos + neg) == (k <= first), "sharp alias threshold")
            check((pos + neg == 0) == (k == 3 or F == 4 and k % 2 == 1),
                  "single-level extinction")
    for F, k, n in ((3, 4, 7), (3, 7, 21), (5, 11, 550)):
        observed = sum(cy_direct_sign(F, k))
        check(observed == n, "modular survivors")
        trap(observed != (2 ** (k - 1) - 1 - math.comb(k, k // 2)
                          if k % 2 else 2 ** k - 1), "integer formula used modulo F")

    for gaps, number, F in (((2, 2, 2, 1), 213, 3), ((1, 1) + (2,) * 5, 5463, 3),
                            ((2, 2) + (4,) * 9, 1172812402965, 5)):
        n = 1
        for g in reversed(gaps):
            n = (n << g) + 1
        check(n == number and n % F == 0, "rotated integer counterexample")
    for q in (2, *range(4, 61)):
        for k in range(5, 101 if q == 2 else 33, 2):
            check(cy_witness(q, k) is not None, "two-prefix survivor")
    for q in (3, 5):
        for k in (5, 7, 9):
            check((cy_witness(q, k) is None) == (q == 3), "odd radix edge case")
    for k in (33, 34):
        L = k - 1
        check(Fraction(32, 39) * L + 4 + Fraction(4, 85) * k < L,
              "tail bound for q at least four")
    for k in (101, 102):
        check(Fraction(k - 1, 15) - 5 > Fraction(4 * k + 2, 255), "binary tail bound")
    samples = {
        (2, 0): ([3, 1, 8, 5, 19, 22, 59, 85, 204], [3, 0, 7, 5, 18, 21, 59, 84, 203]),
        (2, 1): ([6, 1, 67, 85, 428, 701, 3124], [6, 0, 52, 85, 376, 672, 3124]),
        (2, 2): ([24, 1, 896, 2155, 21046], [24, 0, 668, 2155, 18138]),
    }
    for B, r, top, limit in ((2, 0, 10, Fraction(1, 6)), (2, 1, 8, Fraction(1, 60)),
                             (2, 2, 6, Fraction(3, 680)), (3, 1, 6, 0),
                             (4, 1, 6, Fraction(39, 340)), (5, 1, 6, Fraction(3, 52))):
        full = cy_joint(B, r, top)
        even = cy_joint(B, r, top, 2)
        D = 1 << (r + 1)
        fs = [B ** (1 << i) + 1 for i in range(r + 1)]
        Q = math.lcm(*fs)
        mult = 1 + B % 2
        resonant = sum(all((T + B ** j) % f for f in fs for j in range(D))
                       for T in range(B % 2, Q, mult))
        law = math.prod(1 - Fraction(mult * (2 << i), f) for i, f in enumerate(fs))
        check(Fraction(resonant * mult, D * Q) == Fraction(law, D) == limit, "joint CRT limit")
        for k in range(2, top + 1):
            check(cy_direct_gap(B, r, k) == (full[k], full[k] - even[k]),
                  "gap transfer versus direct enumeration")
            check((full[k] > even[k]) == (k != 3 and (B != 3 or k % 2 == 0)),
                  "normalized joint existence")
        if B == 2:
            check((full[2:], [a - b for a, b in zip(full[2:], even[2:])])
                  == samples[B, r], "binary gap census")
            check(full[3] == even[3] == 1, "unique all-zero class for k=3")
            trap(full[3] > 0, "unconditional joint extinction without normalization")
        if B % 2:
            check(all(full[k] == D ** k for k in range(2, top + 1, 2)),
                  "odd radix automatic even-length survival")


def wt_order(p, primes):
    n = m = p - 1
    factors = []
    for q in primes:
        if q * q > m:
            break
        if m % q == 0:
            factors.append(q)
            while m % q == 0:
                m //= q
    if m > 1:
        factors.append(m)
    for q in factors:
        while n % q == 0 and pow(2, n // q, p) == 1:
            n //= q
    check(pow(2, n, p) == 1 and all(n % q or pow(2, n // q, p) != 1
                                     for q in factors), "order minimal")
    return n


def wt_counts(p, o, e):
    if e == 1:
        return p - 2, p - 2
    if e == 2:
        return ((p + 1) // 4, (p - 3) // 4) if o % 2 else ((p - 5) // 4,) * 2
    # Characteristic vectors of H and its translates, one bit per byte.
    tab = bytearray(p)
    x = 1
    if o % 2 == 0:
        for _ in range(o // 2):
            tab[x] = tab[-x] = 1
            x += x
            if x >= p:
                x -= p
        check(x == p - 1 and tab.count(1) == o, "even-order subgroup")
        z = int.from_bytes(tab, "little")
        hits = (z & (z >> 8)).bit_count()
        return hits, hits
    for _ in range(o):
        tab[x] = 1
        x += x
        if x >= p:
            x -= p
    check(x == 1 and tab.count(1) == o, "subgroup")
    z = int.from_bytes(tab, "little")
    minus = (z & (z >> 8)).bit_count()
    plus = (z & int.from_bytes(tab, "big")).bit_count()
    return plus, minus


def wt_sparse(p, o, plus):
    if o % 2 == 0:
        return 2, 1 + (1 << (o // 2))
    if o % 3 == 0:
        return 3, 1 + (1 << (o // 3)) + (1 << (2 * o // 3))
    if plus:
        seen = {}
        x = 1
        for i in range(o):
            y = p - 1 - x
            if y in seen:
                return 3, 1 + (1 << i) + (1 << seen[y])
            seen[x] = i
            x = 2 * x % p
        raise ArithmeticError("missed a trinomial")
    # Unit-cost +1 edges followed by the full free doubling orbit.
    witness = [0] * p
    layer = [0]
    for w in range(1, p.bit_count() + 1):
        new = []
        for x in layer:
            v = witness[x] + 1
            y = (x + 1) % p
            if not y:
                return w, v
            while not witness[y]:
                witness[y] = v
                new.append(y)
                y = 2 * y % p
                v *= 2
        layer = new
    raise ArithmeticError("weight search missed the prime itself")


def wt_naf(p):
    n = p
    digits = []
    while n:
        d = (2 - n % 4) if n % 2 else 0
        digits.append(d)
        n = (n - d) // 2
    check(sum(x << i for i, x in enumerate(digits)) == p and
          not any(x * y for x, y in zip(digits, digits[1:])), "NAF")
    return ''.join('01m'[d] for d in reversed(digits))


def wt_subset(p, o, w):
    # Independent subset DP for one period. Bit i records a sum congruent to i.
    mask = (1 << p) - 1
    states = [1] + [0] * w
    x = 1
    for j in range(o):
        for size in range(min(w, j + 1), 0, -1):
            t = states[size - 1]
            states[size] |= ((t << x) & mask) | (t >> (p - x))
        x = 2 * x % p
    check([j for j in range(1, w + 1) if states[j] & 1] == [w],
          "one-period subset DP")


def wt_local(p, o, ap, am, lp, lm):
    h = [pow(2, j, p) for j in range(o)]
    plus = minus = live_p = live_m = 0
    for x in h:
        for y in h:
            a = (x * y + y + 1) % p
            b = (x * y + x + 1) % p
            c = (2 * x * y - y - 1) % p
            d = (2 * x * y - x - 1) % p
            plus += a == 0
            minus += c == 0
            live_p += bool(a and b)
            live_m += bool(c and d)
    check((plus, minus, live_p, live_m) == (ap, am, lp, lm), "direct torus")


def run_weights():
    primes = primes_upto(200000)
    check((len(primes), primes[-1]) == (17984, 199999), "prime range")
    lines = ["p,binary,s2,naf,naf_weight,ord2,index,w,witness_exponents,"
             "Aplus,Aminus,Lplus,Lminus,T_odd,D_odd,win",
             "2,10,1,10,1,,,1,1,,,,,,,NA"]
    cross = collections.Counter()
    small_bin = collections.Counter()
    small_naf = collections.Counter()
    heavy = {}
    examples = {}
    margins = []
    for p in primes[1:]:
        o = wt_order(p, primes)
        e = (p - 1) // o
        ap, am = wt_counts(p, o, e)
        w, v = wt_sparse(p, o, ap)
        check(v > 0 and v.bit_count() == w and v % p == 0 and v.bit_length() <= o
              and w <= p.bit_count(), "minimal weight witness")
        exps = []
        while v:
            b = v & -v
            exps.append(b.bit_length() - 1)
            v -= b
        witness = " ".join(map(str, exps))
        naf = wt_naf(p)
        ns = len(naf) - naf.count("0")
        d = int(o % 3 == 0)
        fp = 1 if p == 3 else 2 * d
        fm = 1 + (p > 3 and o % 2 == 0)
        lp = o * o - 2 * ap + fp
        lm = o * o - 2 * am + fm
        delta = lm - lp
        win = "F" if delta < 0 else ("M" if delta > 0 else "T")
        check((w == 2) == (o % 2 == 0) and (w >= 4) == (ap == 0)
              and (w == o) == (p == (1 << o) - 1)
              and (w == o or w <= o // 2), "sparsity dichotomies")
        triples = pairs = ""
        if o % 2:
            u, r = divmod(ap - 2 * d, 6)
            t, s = divmod(am - 1, 2)
            check(min(u, t) >= 0 and r == s == 0 and
                  delta == 12 * u - 4 * t + 2 * d - 1 and
                  (win == "F") == (t >= 3 * u + d), "S3 orbit threshold")
            triples, pairs = o * ap // 6, o * t
            check(6 * triples == o * ap and (3 * triples - pairs) % o == 0
                  and (win == "F") == (pairs >= 3 * triples), "unsigned vs signed")
            if p <= 1000 and o <= 160:
                h = {pow(2, i, p) for i in range(o)}
                check(sum((x + y + z) % p == 0 for x, y, z in
                          itertools.combinations(h, 3)) == triples and
                      sum((x + y) % p in h for x, y in
                          itertools.combinations(h, 2)) == pairs, "direct triples")
            if e == 2:
                check(delta == 3 - 2 * d, "index two")
        elif p > 3:
            check(ap == am and delta == 2 - 2 * d, "even order")
        if w >= 4:
            check(o % 2 and not d and e >= 4 and win == "F" and lp == o * o,
                  "high-weight Fermat win")
            heavy[p] = w
            margins.append(-delta)
        if p <= 300 or w >= 4:
            wt_subset(p, o, w)
        if p <= 251:
            wt_local(p, o, ap, am, lp, lm)
        if p in (23, 31, 73, 89, 127, 223, 233, 439, 631):
            examples[p] = (w, ap, am, lp, lm, win)
        cross[w, win] += 1
        if p.bit_count() <= 3:
            small_bin[win] += 1
        if ns <= 3:
            small_naf[win] += 1
        lines.append(f"{p},{p:b},{p.bit_count()},{naf},{ns},{o},{e},{w},{witness},"
                     f"{ap},{am},{lp},{lm},{triples},{pairs},{win}")
    check(cross == {(2, "M"): 7974, (2, "T"): 4748, (3, "M"): 4278,
                    (3, "F"): 917, (4, "F"): 53, (5, "F"): 6, (6, "F"): 3,
                    (7, "F"): 1, (9, "F"): 1, (13, "F"): 1, (17, "F"): 1},
          "full weight and dominance census")
    check(small_bin == {"M": 20, "T": 20} and
          small_naf == {"M": 83, "T": 32, "F": 7}, "sparse-prime cross-tabs")
    check((len(heavy), min(margins), max(margins)) == (66, 1, 33) and
          {p: w for p, w in heavy.items() if w >= 5} ==
          {31: 5, 127: 7, 1801: 5, 8191: 13, 9719: 5, 13367: 6, 55871: 5,
           69431: 6, 122921: 5, 131071: 17, 150287: 5, 178481: 9, 179951: 6},
          "all weights above four")
    check([examples[p][0] for p in (31, 73, 89, 127, 223, 233)] == [5, 3, 4, 7, 4, 4],
          "paper and audit examples")
    check(examples[439] == (3, 6, 15, 5317, 5300, "F") and
          examples[631] == (3, 2, 3, 2023, 2020, "F"), "weight-three exceptions")
    trap(examples[127][0] != 5, "hardcoded five")
    trap(examples[439][0] < 4 and examples[439][-1] == "F", "converse of heavy win")
    trap((23).bit_count() >= 4 and examples[23][-1] == "M", "raw popcount proxy")
    trap(examples[127][0] != 2 and wt_naf(127) == "1000000m", "NAF proxy")
    check(all(row.count(",") == 15 for row in lines), "prime table shape")
    trap(examples[631][-1] == "F" and
         examples[631][1] == examples[631][2] - 1, "strict threshold")
    result = "\n".join(lines) + "\n"
    check(hashlib.sha256(result.encode("ascii")).hexdigest() ==
          "ed98a021fd4cd082c1bee0bef5b358f2db75bccd4ad95e0f60b66d695411903f",
          "prime table digest")
    return result



LEAVES = {
    9007199254806679: (2,3,3,67,409,613,1279,23291),
    1447888547330647: (2,3,107719,2240224639),
    69603313104547: (2,3,13,892350168007),
    146301318223: (2,3,31,9049,86923),
}


def st_leaf(n):
    if n not in LEAVES:
        return n <= 100000 and trial_prime(n)
    factors = LEAVES[n]
    if math.prod(factors) != n-1 or not all(map(trial_prime, factors)):
        return False
    return any(pow(a,n-1,n) == 1 and all(pow(a,(n-1)//p,n) != 1 for p in factors)
               for a in range(2, 128))


def st_point(n, q, a, x, y):
    # Check [(q-1)](x,y) = (x,-y) in Jacobian coordinates.
    if not 2 < q < n or (q-1)**2 <= 4*n or math.gcd(n,6) != 1:
        return False
    b = (y*y - x**3 - a*x) % n
    if math.gcd(4*a**3 + 27*b*b,n) != 1:
        return False
    X, Y, Z = x, y, 1
    for bit in bin(q-1)[3:]:
        t, z = Y*Y%n, Z*Z%n
        u, v = 4*X*t%n, (3*X*X + a*(z*z%n))%n
        X = (v*v - 2*u)%n
        Z = (2*Y*Z)%n
        Y = (v*(u-X) - 8*t*t)%n
        if bit == '1':
            z = Z*Z%n
            h, r = (x*z-X)%n, (y*(z*Z%n)-Y)%n
            hh = h*h%n
            u, v = X*hh%n, h*hh%n
            X = (r*r-v-2*u)%n
            Y = (r*(u-X)-Y*v)%n
            Z = Z*h%n
    return math.gcd(Z,n) == 1 and (X-x*Z*Z)%n == (Y+y*Z**3)%n == 0


def st_cert(n, rows):
    for row in rows:
        if not st_point(n, *row):
            return False
        n = row[0]
    return st_leaf(n)


def run_stairs():
    exponents = (1,2,4,7,16,53,66,207,1752)
    divisors = primes_upto(20000)[1:]
    p = 3
    check(st_leaf(p), "prime seed")
    skip = collections.Counter()
    for j in range(1, len(exponents)):
        e = exponents[j]
        for f in range(exponents[j-1]+1,e):
            m = p+(1<<f)
            if any(m > d and m % d == 0 for d in divisors):
                skip["small"] += 1
            else:
                check(pow(2,m-1,m) != 1, "unproved skipped candidate")
                skip["fermat"] += 1
        if j >= 3:
            check(pow(2,e,3) == p%3 and (e-exponents[j-1])%2 == 1, "lock")
        p += 1<<e
        check(st_cert(p, EC_POINTS.get(j+1, ())), "invalid staircase certificate")
        check(p.bit_count() == j+2, "step weight")
    check(sum(skip.values()) == 1743 and len(str(p)) == 528, "staircase length")
    check(skip=={"small":1660,"fermat":83} and [len(EC_POINTS[i]) for i in (7,8,9)]
          == [1,6,68], "staircase rejection and link counts")
    trap(not st_cert(p, EC_POINTS[9][:1]), "truncated point chain")
    trap(not st_point(p, EC_POINTS[9][0][0], 0, 0, 0), "singular curve")
    trap(not st_cert(p+6, EC_POINTS[9]), "wrong candidate")
    trap((exponents[2]-exponents[1])%2 == 0, "premature parity lock")
    trap(not st_leaf(341), "Fermat pseudoprime")
    print("Staircase", exponents, dict(skip), "links", sum(map(len,EC_POINTS.values())))



def determinant(matrix):
    # Integer elimination with exact divisions and row pivoting.
    rows = [list(row) for row in matrix]
    n = len(rows)
    sign = prev = 1
    for j in range(n-1):
        if not rows[j][j]:
            pivot = next((i for i in range(j+1,n) if rows[i][j]),None)
            if pivot is None:
                return 0
            rows[pivot],rows[j] = rows[j],rows[pivot]
            sign *= -1
        for i in range(j+1,n):
            for k in range(j+1,n):
                rows[i][k],r = divmod(rows[j][j]*rows[i][k]-rows[i][j]*rows[j][k],prev)
                if r:
                    raise ArithmeticError("non-exact determinant pivot")
        prev = rows[j][j]
    return sign*rows[-1][-1]


def mirror_det(P):
    a = len(P)-1
    syl = [[0]*i+row+[0]*(a-1-i) for row in (P,P[::-1]) for i in range(a)]
    C = [[-P[i] if j==a-1 else int(i==j+1) for j in range(a)] for i in range(a)]
    pairs = list(itertools.combinations(range(a),2))
    wedge = [[int((i,j)==(k,l))-C[i][k]*C[j][l]+C[i][l]*C[j][k] for k,l in pairs]
             for i,j in pairs]
    return determinant(syl),determinant(wedge)


def mirror_period(B,p):
    xs = [1]
    while xs[-1]*B%p!=1:
        xs.append(xs[-1]*B%p)
    return xs


def mirror_support(B,p,limit):
    xs = mirror_period(B,p)
    o = len(xs)
    cols = [(x,xs[-i]) for i,x in enumerate(xs)]
    step = 2 if o%2==0 else min(p,o) if o>1 else p
    frontier = {(0,0,0)}
    visited = set()
    first = {}
    k = 0
    while frontier:
        k += 1
        frontier = {((x+r)%p,(y+s)%p,k%step) for x,y,_ in frontier
                    for r,s in cols} - visited
        visited.update(frontier)
        if (0,0,k%step) in frontier:
            first[k%step] = k
        if len(first)==step:
            break
    for w in range(1,limit+1):
        actual = first.get(w%step,limit+1) <= w
        if w in (3,4):
            check(actual == ((o%3 == 0 or p==3) if w==3 else
                             (o%2 == 0 or p==2)), "weight three/four feasibility")
        if w<=5 and o<=8:
            direct = any(sum(xs[j] for j in J)%p == 0 and sum(xs[-j] for j in J)%p == 0
                         for J in itertools.combinations_with_replacement(range(o),w))
            check(actual==direct, "first return support")
        if (o%2==0 and w%2==0) or (o>1 and w>(p*o-p-o)):
            check(actual,"universal padding")
    return first


def run_mirror():
    for a in range(2,8):
        for mask in range(1,1<<(a-1)):
            J = [0]+[j for j in range(1,a) if (mask>>(j-1))&1]+[a]
            P = [int(i in J) for i in range(a+1)]
            res,D = mirror_det(P)
            check(res == len(J)*sum((-1)**j for j in J)*D*D,"reciprocal determinant")
            if len(J)==3:
                b = J[1]
                delta = abs(a-2*b)
                g = math.gcd(b,delta)
                check(abs(res) == (3**g if delta//g%3 else 0), "trinomial resultant")
            for B in range(2,13):
                n = sum(B**j for j in J)
                r = sum(B**(a-j) for j in J)
                common = math.gcd(n,r)
                check(res%common == 0, "Bezout divisibility")
                unram = common
                while (d := math.gcd(unram,B*B-1)) > 1:
                    unram //= d
                check(D%unram==0,"exterior-square divisibility")
                for p in (2,3,5,7,11,13,17,19):
                    if B%p == 0:
                        check(common%p!=0, "nonunit radix")
                        continue
                    H = mirror_period(B,p)
                    o = len(H)
                    both = all(sum(H[t*j%o] for j in J)%p==0 for t in (1,-1))
                    check(both==(common%p==0), "two-character test")
                    if p>2 and len(J)==4:
                        pairs = o%2==0 and all(sum(j%o==x for j in J) ==
                              sum(j%o==x+o//2 for j in J) for x in range(o//2))
                        check(both==pairs,"antipodal pairs")
    for B in range(2,10):
        for p in primes_upto(17):
            if B%p:
                mirror_support(B,p,40)
        for b,c in itertools.product(range(1,27),repeat=2):
            x,y = B**b,B**c
            g = math.gcd(1+x+x*y,1+y+x*y)
            delta = abs(c-b)
            check(g == math.gcd(B**delta-1,x*x+x+1),"trinomial gcd")
            if delta%3:
                check(g == (3 if pow(B,delta,3)==pow(B,b,3)==1 else 1),"degenerate root")
    small = [math.gcd(1+(1<<a)+(1<<b),1+(1<<a)+(1<<(a-b)))
             for a in range(3,61) for b in range(1,(a+1)//2) if (a-2*b)%3]
    check(len(small)==590 and small.count(3)==145 and small.count(1)==445, "delta census")
    for B in range(2,8):
        for ds in itertools.product(range(1,B),repeat=3):
            n,r = [sum(d*B**i for i,d in enumerate(z)) for z in (ds,ds[::-1])]
            for p in (2,3,5,7):
                if B%p==0:
                    both = ds[0]%p==ds[-1]%p==0
                else:
                    both = all(sum(d*pow(B,t*i,p) for i,d in enumerate(ds))%p==0
                               for t in (1,-1))
                check(both == (math.gcd(n,r)%p==0), "general digits")
    for J,n,r in (((0,2,4,10),1045,1345),((0,2,4,8),277,337),
                  ((0,1,3,4,7),155,217),((0,1,3,4,5),59,55)):
        check((sum(2**j for j in J),sum(2**(J[-1]-j) for j in J))==(n,r),
              "parity witnesses")
    trap(math.gcd(69,81)==math.gcd(1041,1089)==3, "3 does not divide delta")
    trap(math.gcd(1045,1345)==5 and math.gcd(277,337)==1, "four-term parity only")
    trap(math.gcd(155,217)==31 and math.gcd(59,55)==1, "five-term parity only")
    trap(math.gcd(1+2**3+2**8,1+2**5+2**8)==1, "coprime to six necessary per pair")
    u,v = face_values(2,3,(1,))[:2]
    trap(u%11==0 and v%11!=0, "one orientation only")
    trap(mirror_det([1,1,1,1])[0]==0 and 15%7, "zero resultant sufficient")
    print("Mirror  reciprocal determinants, all binary supports through degree 7")



FAMILIES = ("P","R","M","S","PR","MS","V4")


def diag_table(p):
    # Each expression is linear in t = 2^d for fixed x = 2^c.
    H = [1]
    while (z := 2*H[-1]%p) != 1:
        H.append(z)
    o = len(H)
    inv = [0,1]
    for j in range(2,p):
        inv.append(-(p//j)*inv[p%j] % p)
    rows = {t: [0]*7 for t in (H[1:501] if o>500 else H)}
    for x in H:
        xp = x+1
        u = x*x%p
        a,b,c,e = -inv[(u+x)%p]%p, -xp*inv[u]%p, inv[(2*u-x)%p], xp*inv[2*u%p]%p
        for i, t in enumerate((a,b,c,e)):
            if t in rows:
                z = rows[t]
                z[i] += 1
                if (i == 1 and a == t) or (i == 3 and c == t):
                    continue
                z[4+i//2] += 1
                if i < 2 or t not in (a,b):
                    z[6] += 1
    return H, rows


def diag_roots(p,H,t):
    roots = [set() for _ in range(4)]
    for c,x in enumerate(H):
        y = t*x*x
        vals = (y+t*x+1,y+x+1,2*y-t*x-1,2*y-x-1)
        for i,v in enumerate(vals):
            if v%p == 0:
                roots[i].add(c)
    return roots+[roots[0]|roots[1],roots[2]|roots[3],set.union(*roots)]


def diag_joint(data, d, j):
    orders = [len(H) for H, rows in data.values()]
    shared = math.lcm(*(math.gcd(a,b) for a,b in itertools.combinations(orders,2)))
    weights = [1]*shared
    mult = 1
    for p,(H,rows) in data.items():
        o = len(H)
        g = math.gcd(o,shared)
        roots = rows[d%o][j]
        if not roots:
            mult *= o//g
            continue
        choices = [o//g]*g
        for c in roots:
            choices[c%g] -= 1
        for i in range(shared):
            weights[i] *= choices[i%g]
    return mult*sum(weights)


def run_diag():
    nums = [[1]*500 for _ in FAMILIES]
    hit = [[0]*500 for _ in FAMILIES]
    den = 1
    scale = Fraction(2)
    small = {}
    for p in primes_upto(10000)[1:]:
        H,rows = diag_table(p)
        o = len(H)
        den *= o
        scale *= Fraction(p,p-1)
        if p <= 61:
            direct = [diag_roots(p,H,t) for t in H]
            small[p] = H,direct
            for i,t in enumerate(H):
                check(rows[t] == list(map(len,direct[i])), "local diagonal union")
        if p > 61 and (p < 200 or p in (499, 503, 659, 997, 9973)):
            for d in (1,23,500):
                t=H[d%o]
                check(rows[t] == list(map(len,diag_roots(p,H,t))), "large diagonal union")
        for i in range(500):
            for j,k in enumerate(rows[H[(i+1)%o]]):
                if k and not hit[j][i]:
                    hit[j][i] = p
                nums[j][i] *= o-k
        targets = {61:(23,289,427,421,193,133,407),997:(191,289,227,221,40,461,433),
                   9973:(191,49,227,421,392,461,433)}
        if p in targets:
            for row,d in zip(nums,targets[p]):
                check(row[d-1] == max(row) and row.count(row[d-1])==1,"local leader")
    M = math.lcm(*(len(H) for H,_ in small.values()))
    check(M == 240360120, "joint period")
    joint = [[diag_joint(small,d,j) for d in range(1,501)] for j in range(7)]
    tiny = {p:pair for p,pair in small.items() if p<=7}
    for j in range(7):
        for d in range(12):
            live = sum(all(c%len(H) not in roots[d%len(H)][j] for H,roots in tiny.values())
                       for c in range(12))
            check(diag_joint(tiny,d,j)==live,"joint versus direct period")
    ceiling = {d for d in range(60) if all(not rows[d%len(H)][0] for p,(H,rows) in
              small.items() if 60%len(H)==0 and p!=61)}
    check(ceiling=={11,23} and all(small[61][1][d][0] for d in ceiling),"global bound")
    check(next(d for d in range(1,744) if all(not rows[d%len(H)][0]
          for p,(H,rows) in small.items() if p!=61))==743,"first global record")
    check((small[59][1][23][0],small[61][1][23][0])==({45,48},{1,36}),"P23 roots")
    check(collections.Counter(hit[0])==
          {3:250,5:125,7:42,11:33,13:25,17:13,23:4,29:3,37:2,41:1,53:1,59:1},
          "P first divisor distribution")
    check([max(row) for row in hit]==[59,53,13,13,5,5,5] and hit[0][22]==59 and
          hit[1][456]==53 and hit[1].count(53)==1,"first divisor maxima")
    for j,allowed in [(2,{7,19,23,43,47,59}),(3,{1,13,17,37,41,53})]:
        check(all((x==13)==(d%60 in allowed) for d,x in enumerate(hit[j],1)),"M,S leaders")
    for j in (4,5,6):
        check(all(x==3+2*(d%2) for d,x in enumerate(hit[j],1)), "mirror ceilings")
    best = [(23,14,15),(289,41,45),(427,5,6),(421,5,6),(337,42,145),
            (133,133,261),(77,60,667)]
    for row,(d,u,v) in zip(joint,best):
        check(row.count(max(row))==1 and row[d-1]==max(row) and
              Fraction(row[d-1],M)==Fraction(u,v), "joint maximum")
    for j,row in enumerate(joint):
        for d,x in enumerate(row,1):
            blocked = (j in (4,6) and d%4==2) or (j==6 and d%3==0)
            check((x==0)==blocked and (diag_joint(tiny,d,j)==0)==blocked, "joint cover")
    trap(joint[4][1]==0 and nums[4][1]>0,"local product misses full cover")
    trap(hit[0][22]==59 and nums[0][22]<nums[0][190],"immunity vs product")
    trap(all((4*x*(x+1)+1)==(2*x+1)**2 for x in range(1,21)) and nums[0][1]>0,
         "square with positive product")
    lines = ["family,d,p_min,joint_live_61,local_live_10000,floor_1e10_normalized,rank"]
    for j,(name,row) in enumerate(zip(FAMILIES,nums)):
        rank = {x: 1+sum(y>x for y in row) for x in set(row)}
        normal = scale**(1 if j<4 else 2 if j<6 else 4)
        for d,num in enumerate(row,1):
            local = Fraction(num,den)
            fixed = (local*normal*10**10)//1
            if j==0 and d in (23,191):
                check((fixed,rank[num])==((63895725799,5) if d==23 else
                      (86811354000,1)), "normalized bounds")
            lines.append(f"{name},{d},{hit[j][d-1]},{Fraction(joint[j][d-1],M)},"
                         f"{local},{fixed},{rank[num]}")
    print("Diagonals  3500 rows  joint period", M, "P records 23, 191, 743")
    return "\n".join(lines)+"\n"



def factors(n):
    fs = set()
    d = 2
    while d*d <= n:
        while n%d == 0:
            fs.add(d)
            n //= d
        d += 1
    if n>1:
        fs.add(n)
    return fs


def field_disc(d):
    return d if d%4 == 1 else 4*d


def field_sign(d,n):
    # Primitive character of squarefree signed radicand d on units.
    if math.gcd(n,field_disc(d)) != 1:
        return 0
    if n%2 == 0:
        return field_sign(d,n//2) * (1 if d%8 in (1,7) else -1)
    u = d%n
    s = 1
    while u:
        if u%2 == 0:
            u //= 2
            if n%8 in (3,5):
                s *= -1
        else:
            if u%4 == n%4 == 3:
                s *= -1
            u,n = n%u,u
    return s if n == 1 else 0


def cube_series(A,L):
    h = len(A)
    exceptional = set(primes_upto(h)) | factors(L)
    for u,v in itertools.combinations(A,2):
        if u == v:
            raise ValueError('duplicate linear forms')
        exceptional.update(factors(abs(u-v)))
    C = Fraction(1)
    for p in sorted(exceptional):
        if L%p:
            nu = len({v%p for v in A})
        else:
            nu = p if any(v%p==0 for v in A) else 0
        if p <= 101:
            check(nu==sum(any((v+L*i)%p==0 for v in A) for i in range(p)), "tuple roots")
        C *= Fraction((p-nu)*p**(h-1),(p-1)**h) if p<=h else Fraction(p-nu,p-h)
    return C



def run_cube():
    # Exhaust signed and totally real bases up to and including their minima.
    for real,bound in ((False,24),(True,120)):
        ds = [x for x in range(1 if real else -bound,bound+1)
              if x not in (0,1) and abs(field_disc(x))<=bound
              and math.prod(factors(abs(x)))==abs(x)]
        bases = collections.Counter()
        for tri in itertools.combinations(ds,3):
            f = math.lcm(*map(field_disc,tri))
            if f>bound:
                continue
            a = math.prod(tri)
            if a>0 and math.isqrt(a)**2==a:
                continue
            bases[f] += 1
        check(bases=={bound:28},"minimal conductor bases")
    original = face_values(2,19,(9,))
    signed = original[:2]+tuple(-x for x in original[2:])
    check(cube_series(original,120)==Fraction(40087950300000,77309295947) and
          cube_series(signed,120)==Fraction(14231040,25201), "source local products")
    rows = [
        ((-1,2,3),24,(1,-1,1),(11,13,17,19),15,81,Fraction(2251875390625,12582912)),
        ((2,3,5),120,(-1,1,1),(11,13,17,19),3,405,Fraction(450375078125,2097152)),
        ((2,3,7),168,(-1,1,1),(11,17,19,37),193,420,Fraction(3152625546875,12582912)),
        ((3,7,11),924,(-1,-1,-1),(13,17,29,43),27,660,Fraction(76293538234375,84934656))]
    for triple,conductor,flip,front,k,c4,c8 in rows:
        f = math.lcm(*map(field_disc,triple))
        step = f//2

        def sig(n):
            return tuple(field_sign(d,n) for d in triple)

        signs = {n:sig(n) for n in range(f) if math.gcd(n,f)==1}
        flips = {tuple(a*b for a,b in zip(s,sig(n+step))) for n,s in signs.items()}
        check(f==conductor and flips=={flip} and len(set(signs.values()))==8 and
              len(set(collections.Counter(signs.values()).values()))==1, "field and shift")
        points = front+tuple(x+k*step for x in front)
        check(all(map(trial_prime,points)) and len(set(map(sig,points)))==8 and
              cube_series(front,f)==c4,"eight primes with four moving")
        L = math.lcm(210,f)
        vals = {}
        for n in range(1,L+1):
            if math.gcd(n,L)==1:
                vals.setdefault(sig(n),n)
        check(len(vals)==8 and cube_series(tuple(vals.values()),L)==c8,"eight moving")
        if f==168:
            trap(len(set(map(sig,original)))==3,"universal front quartet")
        if f==924:
            trap(any(not math.gcd(n+84,f)==1 for n in signs),"84 shift with 11")
        if f==120:
            check({n for n,s in signs.items() if s==(1,1,1)}=={1,49,71,119},"kernel")
            for t,sg in ((99,(1,1,1,1)),(113,(1,1,-1,-1))):
                pts = original+tuple(n+t*60*v for n,v in zip(original,sg))
                check(all(map(trial_prime,pts)) and len(set(map(sig,pts)))==8,"source cubes")
            check(len({sig(i) for i in range(f)})==21, "real crystal")
            check(len({tuple(field_sign(d,i) for d in (2,-3,5))
                       for i in range(f)})==27, "primitive crystal")
    trap(cube_series((1,11,13,17),120)!=cube_series(original,120),"field-only series")
    print("Cubes  min signed 24  min real 120  bases 28 each")



def sieve_counts(m,w):
    ps = sorted(factors((1<<m)-1))
    totals = collections.Counter()
    for gaps in itertools.product(range(m),repeat=w-1):
        a = sum(gaps)+m*(w-1)
        j = tuple(itertools.accumulate(g+m for g in gaps))[:-1]
        A = face_values(2,a,j)
        dead = {p: tuple(x%p==0 for x in A) for p in ps}
        # The first Fermat levels available on this period.
        flags = [any(dead[3]),any(dead[5]),any(dead.get(17,()))]
        flags.append(any((l and r) or (u and v) for l,r,u,v in dead.values()))
        flags.append(any(any(row) for row in dead.values()))
        for i,b in enumerate(itertools.accumulate(flags,lambda x,y:x or y)):
            totals[i] += not b
        if not flags[-1]:
            totals[5] += face_score(A)==4
            if w==4:
                totals[6] += gaps[0]==gaps[2]
                totals[7] += any((1+(1<<gaps[i])+(1<<(gaps[i]+gaps[(i+1)%3]))+
                                  (1<<sum(gaps)))%3 == 0 for i in range(3))
    return tuple(totals[i] for i in range(8))



def run_sieve():
    expected = {(4,3):(12,3,3,3,3,2,0,0), (4,4):(40,13,13,13,13,0,1,10),
                (12,3):(108,27,27,18,12,8,0,0), (12,4):(1080,351,351,324,144,0,6,108),
                (24,3):(432,108,81,54,36,24,0,0), (24,4):(8640,2808,2025,1870,834,0,6,628)}
    for (m,w),counts in expected.items():
        check(sieve_counts(m,w)==counts,"composite sieve waterfall")
        ps = sorted(factors(2**m-1))
        check(ps == {4:[3,5],12:[3,5,7,13],24:[3,5,7,13,17,241]}[m], "prime pins")
        # Independent column tests at each order, including the Gaussian norm at 5.
        total = [0]*6
        for gaps in itertools.product(range(m),repeat=w-1):
            J = [0]+list(itertools.accumulate(gaps))
            a = J[-1]
            A = face_values(2, a+4*m, tuple(j+i*m for i,j in enumerate(J[1:-1],1)))
            # Use residue exponents directly in both orientations.
            live = [True]*5
            for p in ps:
                z = pow(2,a,p)
                x = sum(pow(2,j,p) for j in J)
                y = sum(pow(2,-j,p) for j in J)
                ok = (x%p, z*y%p, (3*z-x)%p, z*(3-y)%p)
                check(ok==tuple(n%p for n in A),"independent order sieve")
                if p==5:
                    for e in (0,1):
                        coeff = [0]*4
                        for j in J:
                            coeff[j%4] += 1 if not e else -1
                        if e:
                            coeff[a%4] += 3
                        U,V = coeff[0]-coeff[2],coeff[1]-coeff[3]
                        if not e:
                            check(z*(U*U+V*V)%5 == ok[0]*ok[1]%5,"Phi4 norm")
                        else:
                            check((U+2*V)%5 == ok[2] and
                                  z*(U*U+V*V)%5 == ok[2]*(ok[3]+3*(1-z))%5,
                                  "Phi4 complement with reversed anchor")
                if not all(ok):
                    level = {3:0,5:1,17:2}.get(p,4)
                    if not (ok[0] or ok[1]) or not (ok[2] or ok[3]):
                        level = min(level,3)
                    live[level:] = [False]*(5-level)
            for i,v in enumerate(live):
                total[i] += v
            total[5] += live[4] and face_score(A)==4
        check(tuple(total)==counts[:6],"independent census")
    trap(expected[12,4][7] > 0 and expected[12,4][4]>0, "third rotation used for V4")
    for B in range(2,8):
        for u,v in itertools.product(range(1,6),repeat=2):
            check((1+B**u)*(1+B**(u+v))==1+B**u+B**(u+v)+B**(2*u+v),"palindrome")
    print("Sieve  V4 live at 24  w3=36/576  w4=834/13824")



# Untrusted ECPP witnesses (q, a, x, y), starting with p_7, p_8, p_9.
EC_POINTS = {
    7: [
        (0x524d8d289ba57,
         -0x31463a3,
         0xbb277a719319fd23,
         0x2be830db92c341922),
    ],
    8: [
        (0x1300606d611789df4ce6bb77864c8b0266546cc5a5673,
         -0x14cdfa9b709276d7ae7cd80f1e61aa7aa770d01634352f82ebb5,
         0x60ed9971d671560ea023b477f1a6d9778df1385fed2e171adc33,
         0x1ad414132c5b12669960d41bc89659dc78b9bbfff238faf1da21),
        (0xb3da1a523101dfe6a0f0a94882e66f3557ea3,
         -0x8f8e000,
         0x8d3976f5164a0aaa75c3f1b91e9bdb4f0d268c0eb990,
         0x9b6e3a32da3336c07e94b45122cc24a1933f8ae24d3e),
        (0x14df2d9d133dd111a872ca9b673a91,
         0x0,
         0x1890e58430eef0e71425f4a719a6422ee6fbd,
         0x5344e0026e3f3d194f2d5bbf1f32fe0de88b7),
        (0x872b5394892d75935ae1cd5f7,
         0x0,
         0x413cca0839684291ca94395563343,
         0x20055d2418650f37058c20c660584),
        (0x24805bb373e577e82579f01,
         0x0,
         0x194a0fcffeff4cb5e49e24e18,
         0x4a3eb90acac7be66cc3293444),
        (0x3f4dc8c0b6a3,
         0x0,
         0x181178af82afa3a0553c8,
         0x2f73a29d14d178b5ecad36),
    ],
    9: [
        (0x49e28fbabb9940f020531ee1b2130c690e245d82bde8556df62fe8e93315a5601bb4f5e60659785a0c1f2b94a2c724a7654da311073720093c51f75773281e040a63dc3642618d21c48bb057bd0aadbec5fd1d2662b4ac03769ebcc0cb2f0b4183e5729458e494eca9b46220e6ed1a4c7ae84097e7977763fda48aab7e215329f6273d41b145f20905719cd44fe44e3fbdf7b84ce13e952ec4c822791a985dc29a319aca128e00f6a403ab4ae18dfd57913fe0feb6c54f59877b1f7af2a4d562222320366db7a6b037d1af295887013c8da2fd025a4be4b00c31,
         0x7cb21d70a250a5eb20d4f38b0d974de43c97c2f8f6057dcd994f4f63ae612cf4ba905414b6927f1f0b9e3b477f59ee720f1f2b1d5c998099c3f5862974597cdf8c780cab7ac4c2e268a89de3892b0ad81ab943fe58e397670e403974f5d6c3236207dc1a79c1811d7018c6cab584a0496b33aaea4c1f1f06fc648e50f5963b295ce579d96d50eae88046efd609165e4316f0e87994a720ebfa08e13c6a82742ae030ee7dfd3b6842e0db1758321540e533c234ec1792d78cb9eda0feab39db07594df9f6db2917db5b5e1eb2e9cb1457637d25f4b349b1e0e3bcdb,
         0x4bf2219a0bfe01eb107080524c2543c1e0b3bd65fd611c83f9079c9766f548c896c692fb359ef0522b7758848b334a3f7e1c4d37a9a534b64d67f045270290809c7f38fd7fe8d37bca98f7015ea906ed2d8d83467fe92ce2c626ec6a92ac9d2c6b112e84045295eaad74c0266352e9d910e49d5fc491729d7fffa77b6d5c859008bab011259ca2cf3ad39eb29d97269826ef93acbdf2676ba0f9a0e59e63a9ca3ea40395158b381d987fe9e3b6a9ed4f330bdab406e4e04960ebafe026266a3078a3b95581f2272bf3c38a5f9b85d198dd71d0732e344881177522,
         0x2bccb703a1dbe0bbe3d989c577ca4e320f4b961f1980880f5630ccda452696288a8a5bc9fbd0e6beb3119252cb5047c5b69b4157636a74aee070635eda7db0e2aa1839252c89116db98739cf24e024f3cf666befcdb8c6b900b01b9b85307f4d49c5697499331ba4085ebb686fed06b956f685fcc27f2d64de2caa4526472d23c5ef3ac1f4708dda1baae683b098387353d57fb6eda5ecae56702e491615439b1a33d12f7f8f38203c0f80561d9ff89a2eeeca9fd54551ed717fbae5e2ac5e301a08e4f72188d8c51b5a35594556777f308f9282190ad30287cbf9),
        (0xa53aec8fd55d8889ee657aa1f5baeca440d6bda85cd46787443b0feb162b2020c043fb6c12df33add1b3ff0e495c3696442c2f95ab97876cf834299fa5c6d0e8a5f9add42fb6ae85ddfe2ac9a68304e9aae1e0e6252ec17a991ed53da6614870689eb49bbff7239f029234a709c1c6e41eb1c6f7b358fa0ec90a4a9b3d9a8aaff4fb3654e7efcfdfaa801ff2f1397cbe8277de6e367c0c6525a0cf84a67747935f441175380c24c85ea656c326dc82410043fd4234d155c015355e5965ae0c37078f6d27aa51682e73872541bd3030e70ee093,
         0x17020fbbab3ab5e3d9f872a99bc131d3888469022dde41f482f86a1155344963cf44ec631a5235ebeb19157d82a723ec8217e458d52b15976dd2ddb50cce0c43740fabef2f94accb4de4015c68b43a5c7c69aab89e08b3c2e636d9b8367d3a91cd01d0dfffd4f999e7e4e86f439383409e2fbe122bfb7afddcd4d8e8008866ce2fbe255751d75a8bad60e6d84e3c51aa597e69410835f02f21c6df3daa1a4cbb72b10e78d962f9b51a7d03b1d724570d0a46dd2759788499b7067f295faded8689a2b9d1e671f3de878cffa9bf8eb0ff39d2cc8e6c1ceb8d036,
         0x2fef672b3de5f4eb34d36ec0e1d5072b6a2612f58a56dd745c49a6d2d66e0c7065bdcf0dc11cdfb03f066c346e702d6503d1add7cbb1d5884049465bac9c118682b0ccaf3e800196250daa4f37835e45cb2933b2031db997c5b3180cfbe17de126b42e94f62b1d76d2b1c5371af7002bf3d8faa40b992c47e02afbe73627efff2e46d6efb049afdae4d5dac6482e00dc589a277e25019c2dfd066966e19890c229375b16316942bda154d7089d9c36223f874efaac498cc70525c325745b60f4b558081265f345c37d6aae52dd4b943849f986d2d83be7f55728,
         0x37d10c9a9d40a0014592a4829c9322c9531af7b5a0b740b27edd8cb3d29621e25feee5d916a42648375be5e2a84c22910a68366baab562f23d2f54a1c06040d6314d87daab8d776124b5b60ad33840c9683652967274fdd41b6c2019cf64ac543827e453e3f5d5af2138772112882b0dda1e8bb8dedc40d113d6f927fdd53d8ea6af7e0813ac10f1e926720121d4f14e0c8188ae4c5440312936ef235306f1b4216920bd8b5023c0728d91392970f13c5d86b73293773e815b2e898f49110ac80f43b3dc3bd6a589621663a5978437894aaa6f5fd288bd5f0d21),
        (0x196b86db0d22150187234df18844246809f9a70635aa8614cf6b8c4b8d41b62c6c593a5f655d6a6982b93aee8170a5efbbb807521a6614d5b00806675494bdada3617d34561c1ad9849d41a8de8a4f86690f0ee8547d58d7c8c9aaa705e794fd99f10817f626057aecb682b60cb7f9ce0aceebbbf681a5ff14a69fba43fba60b2a2e2d07ea98b1da24aa123b3c03fd40a42229c346b87794a8dff73bad0d16faddd20979fb2ae6713738a422f6f7f2536c1699c8c5fcd139c5c2069cc4051badd678f118e2c2278263046ac4a72a653d1a23,
         -0x4720e058985005c1f6b03245a33cdc1a7d783ff44c6bc857d98ae1d15f5d0d3c8b8d9dcccd2e956fa2fdcca93cc72a08e8d561d9d68e0f34060dc3f91eff33fdf17aaea114590d03b9494ea579a74364977a6b1e3e4341259b231ebeb97badbf6b5fb33f5ee634fdc288df7d8d7cb454bb67b8e0079b688fea4b5285bb4eb18c67999fdfee629b6a2d173ad6b055f1f1d45dfea7e99d6f9451c8f5cc608c5e1a1421eb33b3bb48962818ced5854781cd6034147a5cbc030a81f2a904e3e7e8e4f74080f396acbce2af7efe7e012ca7da31ebde,
         0x18f758602dc872c8b030e522a2bf820ca1ee83c3630f956d50f0d9c32799e0fb4f52ea999dd383d15c6258b00042bba29684d4c659b0273264eddde0652efb3eb6b1c1fa6862dbf4e2047f3d6160668497b89bdf8891ca7da2480fc6681a8111925c5c9dd8c95e98b822310e1da1bcfd408f43656b19cb97fef07ce7230b1546d81d2e1556e8fcf2a0dde51fd0dc1af96d665d642f82c6bd7ba3b7080f811d86a9fd96f6a6621b80343cca23a8f993854ec7e09a3343a95f2145ea7261e7249693db29cde05e7d9d5e31a9f3f69545941dde12,
         0x846497d61d9f8ee19d10e30fa56dc6973fee133f64c33c01e6dc7fd45905cbaf5bc0c229600bfeb4f042a9839e10c606c325c6d89534bd3b08bcb5d25444112072842e037d4c89f008fdc53355b91cbf03a352c5c496e7830abf9b50af68c23cc04fa1762d33dc503fb05fe29b88a43969baea8636e1420e39d046f98a2c2c3fcf026c19970b7bf4dcfc59e943c20d6d2a8b99e34cef28f5afc24f44285c80a7c568a6634ec112cbf2a6be76733a1a6c88b8cd1ae22eb4bc0e4c366776121e0306c7ce2a5454915ad28004339e90c2d23ca931),
        (0xd8eae52b1abc6efbf8a4bb404689bf3388525e12db0478290c1e46c8f9a834ae473dadd8b65058d9b0d74c3783c143b975114f8969cd7e96ef3369d8271763a79450f9361200e51e053dec076b02a69d1a1a18cf9dc73a648f416bf7a9da4cb854d59a6612558418f594398f6e5e988e5631129b2a10631c7a69cc8db06a1c2190464b159f321131064161cb1f3a0b6fe07e04db62886402e9101410cf05528948818af7b6784e399eb14d36ffb3e3730e3461d24f4017e4dd7dbc23a71604c9028522a039ee6316bd9ec483261dc22569,
         0xbb4c08ba5a58948a2fa81bd6827db64b6d625d43a728694ee0655567deaa7ee2421ed2293c48f1c6c418c8cf20e79d4069b1fcc21c45e4bc822a528858599cd8d0cada52a82899c5f6061730ad610325d53772f8a34948e9fe5eae77adeeb539ee35db43de9d06cc26c094ddab427f16212e014eaddcd6ee373743bafd4253f0cf3caa22fda5e4849f6359bea91a947806a68e665f2b44c1efdd66d02f0b683c21a04a66f19880d5b675efc07123b16ca5af1c5f253ee039670d032f78f617baf02c4bfcfef97d405d8b78d17dd92cf0e3f,
         0x977d9e33acfd11c740cdd57f7ffbbf1f25e1cea2049d6a328fd8a4f00175a9bfcf30ac585b5b3b25608344352a15801b0226bdff5c013db8c16da5c79a0bf47a2a5ff6aeb78e09dcd3d85b132572dbd99c27c52065a75d04d38ca10bdf3296f9bfdc82698bbebbcceb676cb1977e4679cab3944ab0a2adafbd4945e7cd0dd56791cd6c6fca91b03a7bc69e682ccdf3474f1980b38a9818628de89612dfd8efe17164c468eb01a13404fcdb8392cac61180840ef03f3e2f41959989ff544aac463fed1b5c711d75f926f0c3f96553c0cb5b3,
         0x95b1e351e7366f6f71d3160daa85bb697ddf1aa7e9515134048af402a7625a16f0612025cc63bead405fbdd7ae7653ee9d3f6b83c13fe51c4c7e6666d0f9cecb9b75f2643f33e9bbd658626214b8c19c633fa23eb5a63a1b0004b1e97330e18683eeff91783d9f5f98dc77df4317c479987130d014fc6b8734ab14d285545c0d008f324d3484da93b3ab5b6e78cc60fc047976d9f17a444de680eb4f583f1bbf0d35163ea9ad49e50dbe7fa9196d55387317c9b5eef954249baede60ac7db34420301a244179150068dabc588aa3374633a),
        (0x9ea0a578518b4ec689e2e14642ed4f8d66fc9d37fd440dcaa61c617398956d9f59960113be9263e221c5da3587fdc45126070025d7175565df349acb0c78083086d20348685fb464cf4aea9cc1b028937335f129e94059e9f9f32916ffdb412929e804bfa4f226786b27d9ecb25d8c137870ce8e211b061db6df89085581ba6987fec37cd034249dc6d62a62ee8a1090458e91a5279057c93a6374a3e5f73b630cfb3cd9e41b2b5dead6bff30cf069d867ef2c5ae86ec63b7ec012a9e500eceb200dfd86f49e5df0c2aa1ab61,
         -0x45795fc2eda5f2af2efb8e538070544bab738e068fe4bc9fdee328dcc3a0fc652415c521e9b074d097ac3fd8ef5b289f46160506124ce6ccafed57c6acdccc491de8f76d899941ee15e8e45d8ee740de3a7b5b7ee841f4821c3c62f11ef0ab45a286fc041642da43affebfa1345794f947601976234af36c20a488fddaa50538ac0dc77e62e7304b38d71decb25d351534c30e9a07c35bfc70d283d553784e0059529fc7b00d4e6bb33eec67ca5ad08c67932f0f0fa2fab79403d282f9a1ffc8e535474945c46c52f3f1f4fae2cf14959c,
         0xaa56f2741e8e78e86ad4a0f9e618f78df2fae9268dcd8fe8a2a745bffbf0301624f01195843ef2611c9bfc13446ca6e945c5511fb7b2a479c1fc17603de44bad4d8b9da3784a18d7789a19e6e67cc66f82e74993940a704db6e45cd01d347b5716e06c9b6fc6185adbe3e4e0e310d9d9fffb39ee627c2a68a6ca621c5b7f0c725a0c6b817583fa03cfece171a745315a869806f8cfbb51e1367311e0823b6ea7ba317f3837db3fde0be61a25c4fe24bd1b6287b74982ae1d112b9771bace2523a28b1b62d5b79e66715b0f67f205012438,
         0x8d6d26f0b532b9fa6f8db0a0d51a35449d483b5af9c1eb089fb41b2b7705baced4e6e0642887c48b8d50f30fc3346a1a9d68b64fe8af3f643614caaaf35256f43f0de9c0d9e79f3722c5c5f89bf33276c6008336218d3f69c861cba984c17deb6ad45841107042b1f4dd58cc5a9a4e19a2c92413eee933b1c5ce45361577a0b29e726ebb62bfa72663b727ebe439f8a782bdf66ef8764c6aa9bbc295888e6fbbb567046f13a268e9f5344d6b106e1f70cd4aebed6890b4e823186a1a309fa8c74b3434dfd9b61a296028f3584ecb8d5f00),
        (0xc9c1c29091bf67bdcef8e3facf90f0dce21a530628236a01d0878cde95c51dacea3f82fb8745bd1940f4e67716a45042ce515ba34ace7b695ad96980eb2f17941974fcff1d34fa21d81af54bc577098f7b0bc3da0d3841e0685c1470f56ea9889cb70c71de128cdd20c29062d076c1907d3c091b9602d806b5c190bd0b497f5ae96c3e1409543e951c1fe8f0ef58968dfd07b027b10edd8db9072648b55013dba910a79e07848f3c68ebd65f9fb65f82d28e111bfbd92a16d503b613df30d11e4d0d341e687f553b,
         -0x3cde6ef8c83f2cd5befd49eaaf8fd3914588217248bdb04b78c532bc215feeeffb35ecb9969a499f139968eb845e7c036707105ce87ed7bbce1d41b633c1520696d36b3c5a626a76823bbb10a00f41617f67a49208d3b71a9b4a31dd1a2171bd67e7c28e8aa8e75c7e41c244c55b994700277ae510b4f5fec3349364cd9759620eeeeee5fe1e8f238dfe358967f33ed96cb9281bc664c32954eb8dd6d4a0b35b0153ae3f28e4bc25d6364340f27cf5d59c5f45393cc6f94d4e91b8d08c34abcc00d269f58b0c76408e90ab68a,
         0x4a09ee4406c38158458366de9635dd3cdbbdcca949332604278690677c7d6ed7f79b03c49ccfd2f806fadf28fdf51bbc49ad66103302b05be095476698ffc92593d7dc64436b4ed3a1fa198855c18fadcf350c3c19e21b81fecc839518b3eef3887bda79fdf7efa0e50e1e2adddd958137f34bb57cae7f2872ada48db33ced119bedaf8633204944a202ac98ccc533cadb89e72e9460d865dee41fecebac45945c76fbee1dabf91fd4c14472cced015ee0cd073e166204c2eacd5ce215acebd16fbddc97d67109daec21e40f6,
         0x53fa162d454ea6f1c6982cf253aa1c7cd20dfafd9346a083e118b05717747211cc6cb53a05496fd1522ac17d75e1d4ce2609e62afbeefa8041834eac8f3782c42d06b27db6ac8d1e5329f0b441f6ec5044e69d7063111157b3ba9726249b34b9611afa8c561b807388b8f843db3c15649399ac30293088a9e000483cdc56c2a89f2c4fcc362f8f7ba6b370d7b3501527462b31e1d2c355be6986a80738d0c2a548564b1bb0398e905098d3f97cc59e91e889f2a4bb86e970f83b54a6c08408c6912bbf4c82abb642898216b3a),
        (0x730970ba0f328a47d270fe24ef8c13fc1ecfff04125c31dbd935901500a0491520d41cad50617e5becd6b8a0c4caa0750f7a5af7dac1cbcbda63ad5cb9175e0b284557478abba9f175f3e9d3332e16f75b2c948d9c782211a3ff39d496f377ece44cc081d91b2e01240d2b12e3d5dd6a1f366aa8b48729de9bcc9335ef3fa3c1c0bb8b932425a58bece376a7c836ed398240f8a3cee0621f53ab99e1ded828f475e00230ca780fbbc1ba0ff92d8ad74b129a93704b90ac2c8946eb711866a9b15bde6cac5faf,
         -0x39d9743aeb380d56d232645bdfc2b3b6066543be7d1551153bf6ea0d93488b068ef7542a479dc9fde2257d61ebc7e3c1861ae01033e583226363bfbcf2d0302e17183f90ea1352163dca57c18c7a22afc4972ce5f079a4c3d4422e93d3af05b1b3676db0750446a15bd6c8fe4c36791ce32f3aa350dff7f1ddb6ff8226c605b1bb6ca7d08295187bbb28eedde5450cc46f8885c529409538c1b75685f8e496dd6d88ef1bdea300af84ce96ae62ffcdaed45e6dc1e9134d8d84df13fb717a3af39c6abff0c18cd3aa,
         0x5802c3f5966bc8518c68d9e8c51b140910f59e0462ee85dabd32e8da9a8f35cf99cea247ac6aa0a818ebc74dc03477ba3855aeb3d51539fc099acfcaee7cfc534632e78d1a8926214d284442eccd41a63f3d847d6961f5d490ca0a05fd7a0946c27966fbd9462d5e9c1f978b3e204f54317a0b59b863ccc70c8cbafb7d67232a12f839f0d02201c8663d1599e083fd048eaf799585b52bf30dff8e0d973113c26a4238fa70aa20298217ba8b159ad16422575b7079e72d101466bd31e75fd60041b75fde3c7941fc,
         0x116b3ba015c002ed8c65d05f26a4e79120ca6d0277abdf993e126d60e9c910f5d653d779f26aaa8791dba2ee6b23052b012ada9432165ad416b9960c5cd5b7fa5670c5269e878c3e56d1a5c613bbeec93a4b784fd2b98c882a079eb2bb0a758aaf608b6e6a7c46939908d04f02771d404f3995579ab47af50f5e19b0d64039efabf1b01353a33451c8286c54d148bcdb29a6bd76b8a9f1f834cf46cbab7e92d9b906ef1b02b088194096df71e0e8ecd51c86cd14129af74d32d115e33940ebafefb2d046fa3064a5),
        (0x13a8bf86accedfeb76559dee630a9bda6c7c691a547bc2cbae2d621b83b21ef22df0fafd2600f056cd377e3a3c4a467c97aa458c734ff19c2c2846a42eab785133a80c2e67aff6c311c3d4901926fab24dc969b514ede86da722636e7fa65c45319c53b65a47a3d37f247e610facaf511860f8c160d0e43ba74331e1b1a181c3f8d7e8877f4cd00b3e962309b6e59bd2b857a9abef5d960b55d0f692571fe4a92df600c92adcd030ab9de828353766718967804289111c9b0fbd6a2282eb04c68208e502d,
         -0x31463a3,
         0x23d21ec284b91577f8af04eb200fb3e248696556ab354d349dbc6a17484773f6c08d1b0d75c49b576436e406df17c04cd0480d7a9d4f497d75f7d6359fc2899d54013df05f28e83b8917d89dd3b70a6b6711f55168417cc2866a41b183edcc09a793640195561e2dd0f757ce0fbfcbcf1ef82eaefabd71cc8b715d22fd4cef0568637c116ced9be4eed14b6c1d0d22ee20671e1c4c63106f51f12f80d2dca80bda6ce9290a8d7f12add3d5063ac0afedac4c2c698c693e87f2194f61ccbe58d082784b2d6621,
         0x3de25a8bff8e9156c563623294857e18cc158c0c30888f55632a7590e07799af360f9c1054b69bcfff733e193e369616df79be87bfc11a1fb509006254e8762dfbda0bd4f797e47f65df3b686179b45c7271e899da39bd47f79e04a425bc92d3fa9a011b8070965ea1f5aa160a14f35f4141e5f373213c8041b54acf18a5a83227b4b88b70e553360aef80049a9e6f115056f8ee4bd43a76367172631b8bc2161d490396986f4abbd64d08e2baf2bbcd557c37a3a65acc17009e4a6d6c67919a3963be54f673),
        (0x143f18649c60508f3358208ff0e6deb5b62c2f192219f4cb8171c75aeb41ef37716bb3d57e04e88228340227bceaec47c9bd30007624f2d08e940d4416f091a18c0f6f150b657d1e1b02d4d277e3da30106da4e90a3fac1b86c9afd3c7bae38a08bebb1e409c8a4ecf65874b958f4e1dbfc7f867186ab5f821d17832d0d656d241143c05d5c5b1fd1df078269477e0160a9e9b9ff2d13e12277d0c369cce6902e8b36632cbce2a99db8363b58258cb65cc2b3a84e23f48fb94d691de95,
         -0x1b8ab1868b4a7b939170d14eaa831f468187d7309c976be1a038fdbfc5dae5a3bb6405d94a7fd3310a12745f1995f08f817af18fbe6a21b0fe60cb9d80e57956cb2ceaf57a1a4a7b99d189fcd9b7d95aca31e401e88cb408aaa2c9f68a378eb22b2bba3bae99d58eb9816b7dd766785116348ec4bc6203952dd2f06c9d9972895fc432f3f301fb6a877d0e001bfb66a5b91f93506cc8f0e31103fd57a4c7be0353d60477d78c4b7659267a067ac66e0a7008ed10ad047b00f06f555d2d216b9cac11e255,
         0x2e3ed917d0e6717bed7aff8a1017bad3352863aa1075655f6fa20b6d3e53e63eb936afb8229dc28393cba94dd8d95d3761a79f5c227057f00dd48b8ddc4862a4329178c138b9726f999536bfff8cb51ec3b9526aefb3de3a688edc46060e6dc624c241fb7cecbae076b1eeeb55bcaa1987bd03b4d47f1657cdf7e737784572a7e5ad6d3bd1d83b8423333918cc838688492db826ddb40996768785c27828e13ed61d97b88e1ddad52ad455235c24f8de26f48f5bb3d5e6b9b24568a9ccb43b17ff07fcb1,
         0x20ce773aa2d949995c33f359bada27ae8ae5a1bb0fbb5e09a9d55833d7006ca9840ec14c8e185cb100d8eae854a892552f473756a749b8c3a268eb5ba5927fba4fc8f67dc7446e560cbcfee021ad78d7e551586e36925d78a474ba3e69b80622ff7a871043e15c7b9e70545e4d11da0c01a0b3b23e8be248d584ec6ebb6ba4c3ec4370c2361267e1381379929f41b3820c48e78170b06e4638b3c8dbd9aced56846d3f183b7d55f75f0078e5494aa12b5d0aad0b2b0836ec15bf5bce39bb6cf8bd6f031e),
        (0x51f05a7db9c3f2530fd89c32822d98afd0a145be614898c139df5de7750ccc7a1b3f717d7f86a254182915fc79bc67ea361e50db9d139090841dfe1b6b9f792f41dbc0c1a67e5d9003c47478fd41f7e38c90e6d74d5bc0ad2b5bc428a3986ba9955f4e65c99438b213635e78e2f34c2bc9ba9f7496f1217edb07f67e1026835f4783d14759677c0c7b41c96eab5ae53db0b781dd9f40f2e1086afc1f738d91b2be05de65933f0b9be3459de4096694e19101aac55d40a089,
         0x1,
         0x114373a0966598861d0613e73b7c55bd301e170c0f6b3cf17abb9e173bc219a4af5f1fe04fcf693c2e14d5aede75d8381be7a593e6a9be0ae4663d5a94f462ad3ce9196e7e10fb23bc972504b0addc4c265b9b2ec2ca630f63be1e40a16297311f3b2381c25ad93a834135cba016aa25d3873fcce6da6920ab4daa2594d0caceb68dbabc18d7e4a0549473437e21fcc8abea43f9472f3f4d6c3ac897d7aac73d9a3f01a0a059bfc4a7e068472c82def4ec437903afe73e10042301eeb4,
         0x731be79237bcdb403f795fede6a3ee2bdaee967299cd0e72b5bfffc9d8c88adb45bdd901bd846377562eff2d1cb506711034aa0015f1401c1aaabf0d2316f3b795e24f21e17026ceb96f3c627bfbd33f08cb93238a4e6acdedbbfaa134e5ea3556dd5a6a19a05469518e9008d9aaf2f07e9239b4946371714f49782d5e0cea8daa914c044d438a50a24252d1ec92827dfa4903ca29a3deb17c906cd7361c0358346ec829d41c654f68cc8132317d9406ba95765cec8eb0368574d761a),
        (0x147c169f6e70fc94c3f6270ca08b662bf428516f985226304e77d779dd43331e86cfdc5f5fe1a895060a457f1e6f19fa8d879436e744e42421077f86dae7de4bd076f030699f976400f11d1e3f507df8e32439b5d356f02b4ad6f10a3f2ec9704eca415b27d8a9ad8d2fa5e2956ab1f568284d390289041532af6e2787c60338a566f049f2ddc0bc1b3c06adc99ee8045f4633442f2293e2c5347f5990ccb9f6b03960a42cbcccacf801a4bd65fcc087e319a0c826588b01,
         -0x13ef619abe37312557012f36fb056d04a91af1df67508de1cdc6b9813a74d5701ad0a06a7c130feeafb96835d0daa098d44b2ea5df397fdedac6b7bad7a7c856ffe98506ecf93f8fb5cc6d66195a36b33bc5a3e890715dc32ef4e50aaa9fed8a2c1e99db1bfac43055791c2e812c9a257ee738072246bd2247490dd281c6be4fd67f018ef4fc1df4cab94517a63410eb21954925e3a91054b17bfdc712dffe9a55577539595a266c19677edf552b95ef26d45127e45b3ed2,
         0x78df09e11625c79464105ec74cad422664768e694b14efdcd62f764044502c91292a69db0b4df214552d9986ddbc06f10baebc8e25cd0713dc9d9d539adeb1718206bf79d183b457d4c1032091066bbc956955ece5f44950008ecfaef98e7ee09d61690d6a9dbaff099fa32e1a1790eabbf3e2390ae43a76167930779a681f3aa22e21894975e158691d7c61e43b8c933a72b700b6354b576dd976feace82848801b371e7f337305ffa3ada882e0860b580462cd535ce1,
         0xb4f7e8dd16058ecc243260a85005654eb8c24a42f5c2a6dcf56f402624560dcb69c0ec2314590ae98532efda3ac7dbd893e42b582d7570432438bc9683f1679dc20df0beab2d34b898201ef691f002b0d597917e21aebdf6d11901aef4ca2301e0cde33ba6612d8436e7d188e778aa3e17c14b1f1d3c93e748be31e2b1e8f9e08476a3d116fed8e829f55ff6d41ca41ea52e421636ccff4e86310d0a373cf288290cecaafa4ffae15a8ba493cacad5adf7555bd60e8f11a),
        (0x12ff4ca57f408239c068e3e44712b38b1176489d80b18713197614708375228e0c9db0a99981e0330099f9b6a76793be6087363370e45ced56cd83d663e248c5ad3230f4e8f1469e9fe9b88a128b711a6898d8e5dfd137cda2ba7dceb819daa8478f2cb55f0fa93d2ccca84c5d4416b56de6a9dfe87341b9b77d8f91b8f7ee4203276e753e03ff03327ab742720ecd76252c94665ba5087d362b330b6c313d95195b50aa1d1d9b21f45fcd83db5afebc1871,
         0x252f460ee782a2cbbf39897052a5240051c40c122295798f505839da8d6fe81d86620ea0e7628f2c326f28dfce52bf272751e8b2e077116eb2c397fc23ba0d72b9e7741632b69e768293f5af94395aa9b0353355800ebea1c7cdd0db3b79cd5237d467bc85703dcfa8aedd9d0e584c57e92498d6c520e9cbf51a9826dcd7b26deab5339a11bb03a6cb021f06786a8ec8ba38d39b177707870fc4541a99d64f43fa747cadfe48064749c76bd0d19591138d223dba28386a,
         0x566bb32d49b6f04435316cbf88937a7c260a6e5a9b0eab2bb290284f1b10faea78bf35f4eed05747ae096e82aced4230497693254f9faf6c2788968874ff708901920fd79a2e2ba4c9fb3671366af46a1047c96b93114a01b6f47089a8443c810baa185cef06ee18112bede22009f094a93f1047751d341537286cbed205af320112fd7afaa0c8316fbecf8759855f696ede22e84d2cc644cf8d99a765b52eca6333449698c5f6d552c5c3dabc23872387e71c62f70e75e,
         0x12c9c2292ad1db8d54d49c89bd2631fb0238105cb856271948132d13a9619fa2d323bfb1bfe671ae3fb085d24c9e6d520714710d9f8ee5d932a96995753a94fb28244d03ea6ac8c9971ab6f638601b4e7bdbf2c95738f7f7962d00596d22817db643621ce7e98a7cd54ecb1e7f81b63907ae1ffe316eae68c2d6e9279ef71e4a0b148003e6ae909a541eb8e23706f3744e9a8f7041218447134549915c73746a1da0d3b76bc9611d63157e0e0f69a0d767734420168fc6a2),
        (0x97fa652bfa0411ce03471f2238959c588bb244ec058c3898cbb0a3841ba9147064ed854ccc0f019804cfcdb53b3c9df30439b19b8722e76ab66c1eb31f12462d699187a7478a34f4ff4dc450945b88d344c6c72efe89be6d19e85c0415596b7965d45720a1a0214543c38c6e2fc9c56a814b89a1f6e48d516699623d28441d8d9724b7611f3551082a1f2236cd9cccc707e311fbe85b427f7d45358907d1b33b4f7322262595964f080f12ff5f12d47353f,
         0x8969ebb08f8ea569ddc020723d8a3307d8498eaf45dd7faa9352fe484c19e830d3f41abc869c8678e1330a6b5603eb523722d45d7742d3366c54b9d63f674021548183241e7a565bda2d8ef96b7d3a941888430393052e86f42d68bba149bf0a033d5f32f64b80f2f88b8832f694087254b6f96b13d596f728287ad8e74ece519c61999a0581eeb0198b90e18331f3f3a2174608a80e645998065ea3984fb8df1630099794a2df4391a78ece59a788bc55f,
         0x10814484c287df07184111c77461a259614e7b1de676d88f2b09bf67b32333d53fc510a31e39f526d7cb693908a1d4c8ec8f3e718ae31144598d0bac4191d2a0742dad60286635ae1a6113b605ec26ef57fd19b569cc4bcef72147d94a3dfb0aeb2a464c5d7a64e12b8d89c1c07fa1c2747931b026524bddb9a93b23f9756223b5298407ba5654ec8635bae8df8cfba382a8f6070877e5eef877ca56da8b8286d7998a1f6c2e170c79737e9318947678de26,
         0xd7cdcf8bbb0689c02d3e3f6c334b76cc07c0da619ee8cd8e61e0482d9c8dcef37032bbb5cb9fc467ffdd13bf911962f4f0b97ddd14dc04c9360c29f9dda28115abe7a438018a861ebf8370254c8777650017812531afd4ab80bd2265fb5e4f4102b7f5bd640c2526d6145eda2671a106cf1d6f8e27eb86815acec490023d3eb9d94cef268e1e646a4164ea1491144bd81295462aa79bfaaf9618aea709c3cc59f4acc32e71fc3ad48390fa9cc0eadb8ac88),
        (0x6a0e2c6a9093fc877e2aa3afe71a6afc805659350ac6d1d6cb40058a128a47e695b3b44b75fb7d3d2141e84fe7667c713aed26c6d3c91f56be6fd7f91a2ed5db7b438eb9900fe2f118ada05aebc7048c3782b1c896bc4065244cb460d819f5bd37321ff4ea7e3a13fa69b9c48aae28a980bd17645b1f2fac03f0c87779cad41e907798eed521ff7707197aeab70673843e5f7b4ac5e84ef2f9e0200490aa41c904361fd4bbb88e6853b83e220e7a23,
         -0x469e7f701b4b1cc4bc0295bea9e2f814b06044c87e6281a279c55cab3787db8b2c8ef4dbc49f20ee538aa461b7049abead9048ed3527ff17aa90e4741a059be2b9511739d0fa79335ddd529e3fcb69ca2447caf6edbf93e7127a60a54c7eb284e4ed2c171b6b55b923a3d6fe3a42869ac48cf9d7662e314b37d2647e205ca1b5a90605e7c89f4d4d33f480a54661d693818c0a65470676b131c6849741006e8bf2aff73da8aeca8ca8313d6b669f30f64de,
         0x43576928701642b11265aa7c4a74b76da83b7db3f282d562fed9378d3033389ea115b249cec4a6e05469e7909c02a60dd5ce072e296b486b006a9f735aa8e82f9ce2cf32bfff55c44934de823465c85224536f13e29ad7214f40095a23d05caf0f341f6acf8d8a93b303ac03521b7cd0eb84d69a676d67b8b03d61faafa8f51e403ff10c8ce4cf20e55ff716721facbd1e075ea04a45830b249d79fdb383ef5af2360a227b5f073325fe6c4cbe602693f0,
         0x8d6d8c8fdb41aa64b54dde8dd79b55872d29e264494371b24828ae600088a06f0dde4e6a1a5411aea1a56fe78750848c214d72754421ccc3c81596b0ec81cfc0b9c2c957331da4c01b4e4180cc84c4d38623591a8ffd68c4976f717f81434356b01be1a24cbf7c1a3cfc6b2edd6be47b78d3ec772591ac2f9a7c8218f79ea9e9b1b1aa6e9a8930faefb5814a0e8dbfb606cb048f1f1a079e2712bd1e5742be865829dcdb172557b92c13e683a56f556c1ab),
        (0x125fbf11873bb7c11ff6b16c2afb63e390367e9530e1b1e4cba42a9b86052d1f6d93bf68bdc1c7a359e1471a42cf76b524de94282a64017c5304b6ea139a01535944998de9870600b732d86d4d9db7c2adfa088dd79ac120f30cfa4de2cbff18435db5ad8c5053903d9f9d384ef116f3ee9315c75dbef5ba454ab8e4b64fe394b2862ed4434e428917b55984a6296449c4564d9f6cb7ef74bfa32e70bdf9e4920f436ee8c3669b640949b2637,
         -0x22a3a06cdda1ffb92518a688bded2c9df9057d37e1e071de5a5b8261e75dec424c55c99cccb1cbdbcdf8f2f8f9e3f3de9ea3ad3ad4c0b817c17200252e612727e3c23e025c2caa01d4f791ac4c0288c9ad4bc18ee1bab5927f1971c575c60c15c49480196f1d94bd53ff49adcac83f579bf72dab68d67b00ddf7abedec776133ff65b13eb46952a1eb45fa9a5ec07be40c0faa249409737572d8b503c4756cc667491aed8ffd1034599a82bf74b329,
         0x22a72cb917296eb00558ed519dad2fe1f5de7dd4d42ff4ccf99a27b3524b6f4b68a90bda29f858992427224861272ae167f26b400eae2d3a76cb385a5854ea1136105768d9738fd8a2a862336090e4fddd69ffb588c22005544a24f138f8a63c760e5a221baabfd7b93b65071e396098c3f6f0633459362d79991fa9181ac21bcf26e677d2aabff52dd0712457b9ba1e4e7a583bdef7e89655c8979744b5d060d6e63c40910df4711e450faaea5fc4,
         0x306b4824e12c0d2970399dfa7b1a7c777659c93d8ed6834167e3b4edbf7e54daed49e4d97164b878a4ec9f698521a1343281551d959175ecae740da860dbeb355372509fcc1bd8fc8c01669e4e48ba0fc2bd8b0a0982e0111ef73ea981f6d2bda7c64c844e3893815e44d2b3ddb26168d1ddf78a43193e527aab72d228d5bd0a78e3da7745c8ee4f44c7565bd2482112601937c4a04f5dbd426c44633463813d39936009cf8029f05b8c07dc51a08b),
        (0xbd92571d4f246c60b9567723e899a0b5352368ac34f1e3d20a7c3c6f278b2b2e549fe544e836795d412e11d2f987af9a4fe704d7cb48ed26cfd3c8f33f98e12ecd3e4a12707c0cecf1eda3ae027cc423626b6337c32b4328bc4cf5f0d359ca695b9b5fc4c5dd2153680cacabe2206592557a214e540259f849435cc8d9564669b1b61d3d92dc93cca72ab7a0ffa849f16574a9c0024eeef07d976e4cb854e1e3b6565c0aacc2e61ad6e5b9,
         -0x9be230fcd01434610a9aaf17cef35d9e5799408bdcf6e76b20dab62c8010033a30575cb3159d8e34244bc72a8321326a92f8729a8c361c5821a2a34f119a620db31a98038a99f4c2a9ae79f70f3db93c2d7c9b6a5cff512545ed551955347fb928059f7c06e96e970aa7354f31aabed226ec2c755bda58f41c61ddfb1314f3369f686d7248901db981805c691a608cc4bc090f580eb3dd6ac204eb75b258f319bc7a16633a651b43026afed,
         0xf68fe82bc65dd86423889b202107b8be5fb6daa30b6232a82740894a42db9c0b51a6b2d5470649dc960a543fcc8435ee6d7044ea620e12e22dc278c55091ad9a67b170e3ab45a25d988a0b967610eaddbf918fb55e6f5b7303e2afddcc387e388a4f76dfe38451a4bf7b25ba34c9de204c3910eeacbbffc58a5ce4bda8c9ee5ce6f62184b736dbbf06d98369bf005b20c039f5985fa4ae30bf004e15038bbde310324ede75f27198894030d7,
         0x584edde5df8b0ca732143e932d4f43e4130653c44a7074a04889ce8ff65b1c09266fc3ddca1f69bf96d8fd024f3d023208ffbdcdeeab75f3c209f75f44c4ab13135c45a1dc80127647029230c7836d2329e61c2ea23693afd59e9e3a7e2dfbfa087bc1aabe4af78ae16325da5b1d2c3e301221a1d904d1204634f7defd2594e692460c2c8d36a6e7c8475f6a03db04c4982f49626bf46ecbd36f943011d88e48a65b97e2698283e3f2098bec),
        (0x6e409cad61dee8cc08e13fc1407aa90e4f07a9a7fdc5c62b0db4a76d55d3d8ccd55a533d35d79f51afd29b7fc3f5520146ea7cab751433fb79b94b003d5d72222e291cb5d17940dc7b04f16d2ca02d865ca46baffafed099e541e25da99fafbc7ff1f5a6528aa4d9ce28abd4520f2db20ef9447ad6e3be676ea8c3edaa1188fa9b4635d2f3c5cd0b852a969ebe5f5504456483fa149c3a716207f31278d15acf2c555c1474e9,
         0x39f71dd55da9823036904cc147e1310c2a02aa2494ea71825165020fc6b4d83097ed7e8c4bfc5cf967fa17ea03551156e153a78d365f87b4b5d2e710ea2b6111ffd1e4d479aac8874623f1259aae44440ed32bd7661af9ea32af8e265fda3ea2ab11bddf548ca0b01d85a5b47eb83841fb7bb71945e7edbc7e2610585a63d6ac88942ab5fb277ba124072274c5eff029009cf50dc7d7f3d456603daba4c79337ca289739b6c00b69adad0d,
         0x78b7c2284386f8e3e8a58827f067db03bfe6968ac4757a3c18454abef269b36c7476987aec1a4ee3a78b0c9353c6aa1fdcffd9d14e8c80eb2e6b239c5386b48610f5aa4033906fddd4e114e4cb6817d708f0ed489f439992bfabcf520efe16ebe78e2addb3c0fc9ab97f81a9d93257c720596f17e0c734295b1815785a7b96da89d0da40ed7bf6303a0c6cfb01e53f2e2f0778b784fe8aba0476f9fd6d87d5edbd41f7375846dbff03bc46,
         0x9da339a0a971e1cec8c642ab0f7ef0a88f2e6b06d22235818c33d8b1ea2d5da6e32e0605472a9da82401d2f4b43c8908c8ad8ffabb37262646ed6451c5565aba058d3da105277f456a1469b69d96fa9bead820405345c06c8c06a4ff2b0d32da846bdfecef4d372f8ff31b8d150b3cbc0f314b32d8f5e82601c245ba4e8d9c645e16a8e7f6ae9a343cf02d4347e6f042a3b72af9b8ffcea673ce92549717a7a1b2fa23ccf1d3df5a30b97d),
        (0x88ab37382b6d3c6a9a907b0593ea52b12dc22f4fa6be2e90852ffee5c97253b44921251f6b060347e7c17554d5308e2afc492231259173c41529b916845b9c75775586eb6f003243a3865e1932e075d2625fc43ef6520728172e00c086143762a5e02747f710efdfb4df94844b4fca99affc4234fdd7f1f37b21c8655063b2dc6a067337323330a298ed54e1af7bba3d5435820938ef16ca793c6def422d68af4461e8b,
         0x2740fddf3d72dd2adeb4fcbc2f7abf0b2d9ea2588ea2645bbe1a462b4c26b92a5a929825bec78739f116f2b8b96a7d9d2d2bcd47b71eb1c3e45b9bbdbd64939450cebfceb59aa3acd6f5ba3314f0b5c3bec0b2c13e1d1a6f00f292f8f6b9eda79f8ab079988b12c3b9bf371e818ef656c43e9be9aa42a6517c51c74b7f08aca17c543090cf24f3e8f8b2ea3ce297422358d540ad5597be83a9ae179695952e6af2ac3a57fed4,
         0x52800316aabcd271945c249ae3a6dc558a1e11e778a23c9928944bf99e5427dadab71232150b1156b3ef18a686cf6210c95dc47a6422d507cc8163be6c4d38b931945a72d96e7de97b8f3b7631fd177b3a0a518778541555f73c0d0c9aa2783e0063ada81a1d45229b9f6f36fac1c1f4a8fb544e57eea936b7291d57e5b4630b33cae0b0d3a0c66c4fd1d3c2d675f6e5786cfe4e12bc5eb175f7bc2a1243b8e328a0776cc78c,
         0x2b049ec57e61c4e1b9f6c3e7cf55b12d0d14cfefe5f40251c42fac2417cab3e91d6bc8ae802e66546e086cb028730fe29e618f3a73164747b0b7656d4a6b75174b19a42aa4149090c26360a804db40a074ed86c316808797a7ec7885b427e7c60bf8c4a5d9c7c81bc3bb5ccf73c0fade0e1b73d29c851e2a4c0650f818b016c79d4f93fdff142151b2eb88aa7d6878c8978bdd6d7c526deb5d0a12f0669ac6fe0c42bbb38a7e),
        (0x2e132cd6a1d6054a8301a2f8fc7a7786bfcd6c0ee097231c560d89dc55062d23955aa89d55af5ba52000cfb76071ec1b8c1f8d5df3853856fc631625aa27310d5be7df4248556f4c939b422ea865c4095f85772481a3eb6de0181948bb7da2e9a9133ff495d2f8859f4fe764845371919b46cfecc3709dba2474dd406a2cfe2ca1abeadb23f45f7fab76f9abdc2b1cc168b522cb7c72fa1c9cd833ba679def5,
         0x0,
         0x296f3ef652ef43433bf330877e5cce5bc22547339c384042a31a846ad048d8758be7197028f4161531bbb51062def8257118ab0c80e8681968f7edf1a630e373cbaf13de2b155c22c4f389b09039473f10e575eb31f72367a7b82bce5c651f0b0a48f0fddf729a591d2b33ca0a0cebee3678fedae3e9474a082b4bab67ca93d6345ac45a570300578f4d10a0ae7f696ce2d74e5219cd9967658009f877e511967fadbfb,
         0x57f67174544c79ef40104eee7ba875fd9c258f246dfe74422abf322539de5d07c5a2a7b568a4eafd368e676d432398f4df855d2f933cc6e0dcd5de9cfd973c966f8965617f5c966c1a585356f76f09b4b5f9d5d12d89b5c2fbe3b463e5581b51abb2340a968b3941317091616d090f6340235dc8eb798021d7ec43f98c6c8e13380945781615f0a73b80f39a222d5deff936fdf90898175e3489d2d081c79c13997b557),
        (0x47c0f080551b07d98db4c5aaf80b8ca021fa537e81549636cf348c8dc4c114fb8b39ce7ab7119325c85d90cc449aa11293aee8a1426c3515fcf9c10ca6e4c612553f01d438d4716c790cdd720c03be9b40b8e4768f8a91a32b77d0247d5bef9382233bb954b702af47e3a37cdc4e999617ff426372d77e0e686e8d667807b7b85789721f2bcdd2880e934db2a8bca025adff65e742b89eb36c2705f349,
         0x4c543247ff3b376bb858d964300711fd90404ef77672c456bdda1c1e1fbc15aeb23ce34de2d4498fcf713edca6d275939f4ceef903fdd9004bb96b8d4ce6e9acc0ef71f888ebd8a8b74b75d151244c1a4ab11cf00c41e31505140533bf600b85aaa2e0e934457b4de4c3a0aef130b00108d3a336da2382a8bb1a98f4e22c1e7fe1132dffe6dcf168fa49b4d30a97997cb3a050a30c86aaad28170d4c5047fc,
         0x2427259c19aee1712ca0f9d0d01a3766a8802ff9a30cace25ddcf3c119057f1c3d5ee4b8eb245e5566cd469f3e119fbe1c1f51f5d5714c0ebedc598ccb4c56934bb10cb90f23ca42e686124799e01970288681978346a00a65f3110d88888959b6547760e0f1218cb9f2d7237c210e1affd5b9cba1ce6d14aac65fa69b21aa7fbc5c8d93cfe1360696f96b8633662f6c21e5fc59d9247c72ef659e92bb4b26e,
         0x17ca1d3d56fc099e506e8f257b120c2bfe83bc61642b1e479acafc03a65a14564a9e6a4253601d23faccb4525987d50d44b14f4eb2e1e44e8f074a2cef5f64bb22b0f68806704d1aecf2f410ba360d29851865143c8dcf6ec33527b6e9543ac536e6ac1dce7e6faa9dac90af0e7912db34de07e80f1366683d56a51606c26da1c8bb33f808c48c6dc02d239e6f2652e2250ab32af240b210d843f01486a2458),
        (0x8f3a43debad8a3616ab4313d516e620f3c567bbf2317a09d4fc1387f49dd3b5969bebd96a2d1bd6cda4dfa9b3b977669f2649ef30b52c0cb94296d629c7b4e7d6bc81f98a55637bd138ff2eaa2b6267fb74e2036e9594bfdcc96db7e03f8a490a13f349323d0ed4e2ee7383a97896a4ee88535111eceb6bf5d7cd8914f85cffe10600775a98ab9353c72214cb987a9af3a711c11444b0eada4bc1b5,
         -0x1ea4b0e47d14dc31c0f2d697b184911c96c65f6e9a1cc4bec55226cb0f47c895a336ad95e94a6e6390625e91a6c4c54c970f53e96cbbe8232bb95c9a8c2fc8a54466e3258c859d45c2450ba9fe0b89a57b8eae720432ebf4dc4088d1c010cf3941fbb615fa74cbb4de18e19e7646f21295fd911b13ce218ccd53375131b134f063bf48eaacdd697275f7bee38525eb17466f620a17b624c3c53f848e59,
         0x2e741c2bf6758d3b27867fd3ab7b4c62e153aef639338416707722ac5932d6088c5e41c8eabb79c48e2dc946570fe142a52c33f5113f520437657618e1890b1f88636ba573920be64321fe6496ac7e23e0c1b95d12843a1e6e90a1aee582313bc429a186b5effbf29216a89e226db90f2f06feaaffc5f6d6c04e99a47672ab1950c9b936e3b7dcaf1e5acd7c457276098856e360dac23354e00166a7bb,
         0xa4cfe2d22c61868f86f1b47441d15b0d41f102cc1c8052594b94929677f0b125a85e4db927bfbd191e591df50c4b136a64779065324870862350c3e8edfa0262db9df0e4e4fe484a36bb386185eb11c5bf203f5e617f12f3782830eaea4735a4a74b008aa9c871fe703c272bfd11b06228e8ec9822bc930b45ead4201a39334bbfca088dd73f32942dfbfd10266575c3c3ccc9656a0a71bf61fc8753b),
        (0x32ece4ee7b52b73f14df5b76835a7282929be7bb6d30391b7d11802d4215c5751fe8cbf14af53da98c327b3ce1fcf6e7179b3e34484aef37511fcbdecb8c8daf704727adbda17fe8347772d094df0fc5debf132da9e76b377e4551ca67563c111d73c6e6e2e6011d805d57026c1b52840dae8195829d07ef2deaf498a1e62fe1f354f1550f79f754375a7eb0d44a40a681d663166b52e1723cd97,
         0x1ac0bfb9bbdc930cb642a9a60cb33a2685013d70208e43fc7a1e92621c9cc1eedea210fdad940f1cbff8227dc19e5dec1bbe195566bc997a3e2cebb20560dc31751542bee51ced3df481b7739af6cd5121146daf4b6cc18eea9e67c70124edf5ea8334091f049267010046fd04bc45ae26e1c2dbca2bcad787022effbcd7b1e931f86104d56286b9f405f4449f7ca1d9535da8b8d6386e6142b1613,
         0x8d394ac56cbfb8e0db10ff6d13e4ed70b52b5374fd375d31c03dd84b6247b6e13061bf54857fa184b030e175313e3a35121da517740c258d5333c29147701a3406e8718e42274ab8faa23d42bba8cfca69b8531c78dae498a82267e9d1f1fee9b10bb78a2b3c4fecba1c77f3d552227522aff4a6d4cb3be8c006f1b8c670150e34d2a8d6fe26393ca1a87203254c0a01220bc55d82969a510c5997,
         0x6592224278d27df9e80844daa637d47f6e08258d9c0c1859a331bc68089ba63e487cc0d3c3740e1adc44b73b9d5ae3af87bbcdc2d8893c291db01707e94d0bb212f593f2e25c778d0967767a332447fb32755eeedebc7b7ce1f250f92a184e0941b7f6cb19df351599911ec90a65d50da9cde93ee801308ababf6fd52f3744c4385f9277547d8a50677e74a074c726725e057d5ea87bdb3dee49a36),
        (0x32c9fa128e90b3c37e7868ae8b5aa431b07298f2469fab55b2270559947fadadb879f816bb54739a1245eb2b344904b3dbf4066fdb641a652b91d79a9148abb960d49586f0dbe8b835d272221d99ce412ec4e361d1ad122dd7c926cf4cde0e173880da95d065b4b90f4a26fcceeee9fb55be934899150e864b3618031cd278314f4ad983906acc7a178b76fb018526695d1108d2b7f73a310b,
         -0xabb2296b58819018b2e82e97697fb0ccd3617dcd5a20b34816e72f02036112c6ac3101a950c7fa9f473125571002f5fee392aab5383f252a148467eb078440f3be46f7cbd812bcb9bba52ecd401d8abf20f1af2b068815022a09a2f29bc0155724f9f45fcf4a1eac27a9aaa19ee45a335333efe00c404c720a10f92e57c224a8a68bfd4e192f133df9bdd425dcb531519c7a5f9cc31c31b62bc,
         0x11683b006a27d1c40c5eeaba4b5c9059c8121e9891034aeae04fa6813ebe10273719634b1a0f9aeb77c2f0259098b1792d5b3a11a18b0bd7588e3e3a561598ab0098c1726927a2c4d929c0212945421aee7dfed3510d7ecee308e048f60d5cc76a5acde75de93668527355ef1d86aeb5cc845615c5e35d161f08d8c5a112467abdb072c3896b76fdae93fb5bcf086b568ce9b98561a81db7ed5a7,
         0x32b5689dbdf5af71aac6a116c7a1dcae0cff6d9428cbec2169d3b545d07d7e018a7e3bc2007e480512db9d001856817147b6b13a1c2616fc2e7889a4752a9c9427694d5f9dac473e539c03cc6cabdfaae5c120ab6ce9d6fe4438f6e9de69c272f6e7dab79bd886f68d3f87544c7a32623815f6a8777963fc001d67f9550d36b61beac369606cbfe7264ba29050e4b6cf5cbeeebc0c48ce2764478),
        (0x3bb2509c48cab777d14a322ea038d360f53d01483f1c305c4fd039c3ceaea40a9d08674f95a24791461e803a1384a085f1a53305904ba634a13b6d4ca311e7215c70efcc9ebe52a293df55f5f07c04a3736b73ca8dd75f33d9014380d0935fc82e2ad7d1abc78296d05771603032c25330308bbcd4c64dec4a9eb4fcecdc4afa53e7d91db50ac63022b12d15629d9a02eb,
         -0x436e1a1500bfccb0bbbe487594712417af35ba060678f807258ab6582f64c03c5a19003f4faf54d763ee094f0499476222e88e6064650b2408180054959b4c2b46c774dc6837ac93320bfb818fccb66585e84edff04528d3497057d2f3bdb49cbdc02591eb9efc7786e573e404542add4d0d20da0a6503106705bdb6f8ebd790edc8bc2b4e8ede1aa5dc115ae88ec07b551b3c7225b1ce5d3,
         0x2d6829a22ab04926881d98211cbdec64c16fc0391667dfc953988f05cb2d2c0989aabf650a328f48a9d1dface386b7f10fed283fc10d61ee4bc68677725af0d17598fcd82fe3296a86fd2a3cffb13c83198b8e425997d83c0dfa7f534d8649b5099cdeb573cfae0deebdce232b43ddab9a2af1146737c2646306728e02d43caf8080131f3324312db73d83f48a5c8b212d754d4d542d432acf,
         0x2a4dd80848a475c2974c2e216b37052d9f0bbf013a47eb870203f61e51a42ecaa7e6073336b3359e05e1d2e9cd008474c6bafa63bf6fde2a66bb2d8f2e572cfbc7d4421ce13940a53028b173e3748da34e4fc569f090aaa5407e27039448ff48a868ec71956f44b3a060ea814d51d3d22830a6573d8a5a21919660b42f3d375c0e8ad6c26f8204883c930cba2d7feafa5be3b0b415e7709c48),
        (0x922542c60c2cdcd0bca386bf732d240f1dc44cd935c53473935f119f5b174ed103a3cd7a550d8438799b4f8919ca7f11374e363d3e1d7b3a3f448620271220ac88bc1360d48e1d211eaf2e3577afc50aebd3992852d81ae46db7ddfc4b3a0bca0ad7858987d79298bf3dd8b66f71dcedc98b05c4e686b915e9e1c511f6c32a76f7c740bab8da1f65f2f4722c7,
         -0xca200000,
         0x359815493d332f8cd17dd223aa6b778c65bcdd236bd477d69b5d70ab0751265668344d418c991be4dc8ff3cfc864e4b70c54928ad0485cdf4627b25c6343c3f923542f1ff4f87da58c9f20eb88ef164604c0d0613a1a6ac90829cd86afc2018425b7921787fc06188865d599f49b6d30dcc73eb6cc498aaa514d3f49294dc4903ab74dc699b23b6b209b46451c7e94f1d5,
         0x39be4c173fbdbbb8924511b9b2c582de20cfa35caa831c40370a188eed5695673498815aba9f50247950fb074c2bbee0b2e98e5b1a3ea94d722bbbfba05db8ef17b21995cdf3aa7613202787f1260ae87d79cbf157459788101e8acda7e90c40d6bcd00953380961a73c8034781652b2772b1b75f95288ab308f31e62424be31c586da3cb8a531f030b67ddea9347c304f),
        (0x53830195bdd07e2e22a6962441d0a6e41102750e67de671d78c89c5b0f7b08776fcb50d8309a02696a0f9b29c598489c1f9a6822feec466a6d4bba5b840a5bd04e22543754e3b25d1c648355bbafc5fb22e88e02c4632b38d0f28c57ae85aef8693bae641fcfe8238cb473e44cd544f53709c33bf3f9a4a8841c6ad423267a73efa45eb6e642ec90d1ee4161,
         0x0,
         0x828aed64f3c76103985cd4b55dcc5b633e28cf344ee2828e3f2e625e5b572f51d175acff65e409de1166582a708c1baeb472b7727d2a0bf856e39283be9de26937ee61eae7cd8218f8ebbd0f371be42c831e5da01aea060bb128e46a25baf48dc5f3a774c24facfd99e768da095c57c61024a7ec6869b8c092e4acd43f41e9d899c7b64447709b5dbd6e1bb39,
         0x44a235f15289159f8ebf5cb63f8de0fec71b2e2481f9ed62366b4cb4ee4f6d82f9c2484443992d0cbb1f84728280050506a5b4f3f972a5725930fa4d4be37af331ee1074e07ea67d93d7a4fc41f18f2e2040c76fbabe729f4886ac0b2c8e254a3db2868277427288f8c8518de15817fa3487a2eae7418a3ccf78626cdf491d4a7d95bc2234163a0656e94fa92),
        (0x1d129b6ea8e0a3c989f4d141f5d45d9591286fa89cd1bb5a4d5d12b75c662e34a028c59dfca67b7f5e180c55ebce40f9658d551bdf6fb9510e6986e22813aed7f3e28844c72a030bcae806edf15fff33a3b988251dd4d2627534defb329d8f13f7392244f08edd2a6f846791551776e6d026f1c4bd60abd6711a508357728955026905e96fd904caad,
         0x0,
         0xaf0484b4808165b5c290d760f65ce227469dccfbf6d21311e327dfc92f4dd6efe35bec3445ca827106740c159dd72588a8625d20fd69612cf0b1dbbfdcda7b6c5660fca7a43d5c5b5e0fffc786ae611a0329029bbc3fd0bb86e82a0c749958b352182c397c2d5112855463bbc25b64603c5e73f259bd1b4207a335a2e7edf6731285766f0efa53495ecb6de,
         0x1e8d4d10e52eb5beec921d5d164815f60c1655afce2e0f10c1fa77c9b4b3ff3cae768f45347041fbf1e4d8697176d8ffaa3321e742d2a75c73a597179439a19fd48b525592b4f25475c762f588bfb7e84b90b87f691a1605f200bca78470067a62009f638000cc73d42745e1f51ae2b407b6683fe6e1d09cac37a1501c40c09b59ef058ddf401afdc70ac555),
        (0x19e9dd9a851d94c537b2b5e6d3271444235e5c140b7c0e755202c43f7cc221c02b29b13e4bddde016e88cb3ac816fb3df3defe01a6fe69e37ae0013d748b2337a82fa30e722e4cf0819058cb14f902868b7f83d9e5bcd39d80693825e7b4f61760f610267627b1409a3ffc178fb8ff13ff991c58cbc0b33f7c5b9a70fc7d1af7a9a1921bc25d,
         -0x9a78ba304085c5f1767150d911a1218eb2055778e5bd4bd6a6670b1e81a454de8ee16221858d144739fe2a312613b777e4f02e91ca72777ff0a45e10bc03760b79cf057d060fa3e770c5aee244843c6114c60ad5ddba4358225cc6e8fced435bcaf4faa531ff7cde9572e5542342e752db512fca8a4a6cdceee471d8793d65b086386431189a446f6,
         0x195f50b967a7d4bcdd058f1fb905b87e03fb84a1a3ac790fb9dbf9d7de61ebd8738fd0e471c38aee0c0c4fd3301e1e436732d181064bdbb9b8f52f1b046e43284b9f4a1071fc6461144b3692b0f59deccdaa5410670407f44a841f25ceb9aed29f9ccc4408276c540d69d3f38f15ad9d8a9a1511afa842abc89cfa0002181300b7d4bb9b4b88b49745,
         0x16e2af856289431d6d4b040b266c21c2b164234609e49efb5f1bddb35ccd82f38360143882cffa0bae618c8edacd439872c91920aa21e452c7d6f89420b908685e1a55d00c52fbe5e5c98b7b45a939e0ed4830af7e2bd391371cdbad385af5676a574966b2701c26b0a75dc303279e5a7d43970475a052db9f00d6344f4cedf6c40b2460b3b5a5004d),
        (0xc3b097c19597f1baa5b149953289821c838f45fbabae0d37aafa661dceffd3a399b459c21d8814b883cb3083dc8701ed54b9350bf35024082ea32f9ed8fd0ba540c599ccfd92a66efe8b624e78bc08407eaa4d2ae7acb946434abbe5cf1c0e865b520e91674e1e8a7273f7e8780850babd2cab7f5a7a4946e4e2307ea265e117d88c385,
         -0x54b452acc9e18f83da90094d529dc36f3918f3b5af1aafc2eddc7b5d1c5463140c8b17225a31e5ea0112f29f713a654aeb44f67dc3246bc31121001924bd105bcda4a35628498a35f346c129639f3baf3141574121dee1f949a94f1d4e7ad38e371393c6b14e22953b312434da2112e86ffa3d355d9f101920e16a1b1b4ab25ada3718a5cbc,
         0x57c7a2b0206d29aa3a2a1534cb0ce4bc71eced9640cda5ad514d091920ee2fe881d2e6313d8fe0705c8ff693fc8ae4130e877fa6b843a38b2e2afbad7bcfafb911013a52323b4e6a9244496bad5aaa21140f16848799c06ef983185321905c178c934cf831e479413f9f81f4265f489ccb3b1b67c5dfca499e8d9d03d3d00211b80900e1a7d,
         0x5f9f680186d7b967c065ee13eb2339bf4b9b58d7ae75f218ad8c42457bb3df509f1dea8d9ae7b6839bd4b4ad7a462b39c26e3b7470afbcb48919528056201c0cc939ace645dba63535fdc2adbd3ec20e8809f4d7da020b1b43e04776e8094e6ab580c8cec392d4c6e43fd39939470b860a2c5a96f600694f89cc9a026e6a89db149bf82945d),
        (0x445240adb8cf5d35e7a0c9a6ddb5fcb8de97718c7f5226a7a42bc7d4a41754ccccd623b394a74305da657d14cfeab4a64d3c62789b78ef83c5eaf14a92ce2d70126eb6e83a6a528fe24a61cc10e0a20bf35ff31745a7d7970d157f80529e904e29338bcd748acdd7209fa629f01a83cf0b3853024fb59c6b3e7a27964f40b882bd93,
         -0x223d1600000,
         0x73778a8c98b1b60f13c1a482093bbda3bc6173b530d41bd8df5f92392cc47d36e29f79296c9683452db704ea4050098afac4a58d136cc9583dfcd0d7968467eb6bafceaebcbd963ef5102ea0af982e75d09042077f7b193fd27f2eb334e55b7491ccde27ec34eb98527f8d8848db7237375fd6943df89d4a8ecbd20761bafcc18b7f3ff,
         0x5c46b88e3bb6dd00e18fe3d420c3093ea72bd8979346b64d848508f2eb879bcada97a649f51106a47bbb56932643b1cdb8814653c1eb8398525049ff07f11d5271bb5d379ee4662d6641ccbcf9e0865f8f5653647b5c107c1f785e068e8826d727a38df0156c35c0ec92dbf95153463cf17cb8d456698653899c787c72c3e1bff5f803f),
        (0x189665ad524acdaa73b607b1939d39a19af8a495861009c00026c9c187ac2a778d3d952b1b3e92ffe8c01da12116c19db374a81d952184737ab254b80837ec8e2976e531606065d1da0fe6b9152aa2ef3895fd6dd18186546d942f9dc466732d2b3987b92e0d1ff5183fef7aba288634a9e3c9ba595addfeb64c9657edc7d0a3,
         -0x223d1600000,
         0x34ca616b1c5d7820d91e6ae4d4cc391de07b20f9a1ff223323f66f96b037f0397e93d427465f0b937e209c6066b5ac873646b94e2d796df13a8d88d06540beec55f329162b7f0ab0d649f37e70ceadb895ee8570ebc9a98361cd3cc3cd89438909c718df01fb94b29611dba0a88b03068d6fae7e14f191462d81bb8d32be3c88b99f,
         0x29912c49c281d3751834b4a7a58adf261e25908d295cc7f2310c25a22d902819b87baa91d4787b8ba42da7dc49c74068d08c4bf305d0dc0e30819069199baf64b6f5f84b62a4e17286b625c941b1782de5821f0b72afd5ecc724a200682f3e5e46c4121d095cde09493aa8ffda6ac88ea693aefdee7566050bcbc261aa137ede9196),
        (0x19be764def2a337717e8aeb067fad7a93ea97603eccda0bf0ec1a7166fb3c1b44d1b848ce89a28ba1ecaf45fa9247d72a0f4f59c1a61f1278e40cba5cd3c042e4dd5b9f3c71c748fa9aee1bd4175596ef8dd5e5af51cc3cf2c0b8806aa07c4efbcd7cb8d9466ae7fde8a66f42e1e98cdac94953b6dd1bbd610e19375c3,
         -0x2096c25bdf000000,
         0x131a0da49606e1f837c5bd44116f403d0e354d68f10861a31e36b6a5d62192141b55782cbfe8144c8a9fe732f9950ee0483bdce01153c5fdfb88cbbd36aa1f0ec618e4fcf5240201dae766bc92b458589365330db19f3bcf99dff768a2168d1f16c9a1b428b920c80b77336cfb96b0c71f18a17244c5ac8acdb8f7478839c4d7,
         0x910b00694c73e2f3150e583afc5460f13aeec244afcdd2a990ac3cdf3f96ef731ede95828a76acd46ff7d96889bb7b328aaa3d28a144dc63305b0efb45db235d01dad01564ccbc4035a313f2fe0d679a8b2e2ece3a667c9191811bf4b7ce24d58242691a7be546a62fb4362364272e476dac35d21e1d687bd6cd16360f972db),
        (0xfb6a857cc550fe68fbcd4be2fb460e105ab5d7376157ab1ee8fceb95f8c7f66bbc7bff2471bd89d7807e3e21e1239e8a63a16059c3dfc7867cff80dc6111ce0aab621ea849df66b95c4ff3083d13ba73881e50b95d2f5c1ea78c7ade5a6e478e69644d34a1e47b2071bd23d98e99b1bc96a0af0b677b96cb,
         -0x27d2ed3be31ec39a722bbf3d000000,
         0x179aa111141115209503e93f21d42f8f48a000f0f5635b9a573a71fc24b7af3584029434be922d89ee6a2e11ba75d44d1bf59a091c76f33b41ec83250f9ec8b01da0167aeb74dbf790e46a5f111251d7829e61231d76a47aec3a63a3bdfc6fe8338fb6a68b494365ad243f1896e8931f9b941e94d02f4a2a91857e86af,
         0x88fe09d10e05cccd4f4cc81ecf7af8fda3b7a700b4a5791895e6ca16ec2a71c65ed6175587aa19d1ebde6e5f18423f7b7ce5c7d95706eabdcd0af3de46576c48a448ae8a16687c9f89dd85f0f0824a11e71e0c51f6e16d814142bc126a23df250f2690e03f2a70003b084e21817d98c0b63fc82acdac24755fea9d96e),
        (0x14f38b1fbb1c15336a511ba83f9b2bd6b239d1ef481ca397e8bfbe4c7f65ff33a50a5543097a76274ab52fd828184d3632f81d5cd052a5f5dfbff567dc19ef1925b2841555b79de2268625238cfd76bd283ab2a90d9161c1a11bf4d140eeb9295231cb9259150b380116b0ba9ffcb90620568d1516f655dd,
         -0xca200000,
         0x162774fc3a04471293de5911a6dd6752d013e4613b0f2ec91f73068da89459bcc474a029b0b1f7ce82d2ff2465df7a06e1e0b7fc46730c5e9aaf730128855e8c89e681b0f55c4f148a2a04b71cbe78a2c1198a4eec9c313efa8d1e4a7a823edbb9e4ce6b2364daecd53ffe26ceb963de3b8bc7fc7830eae6,
         0x2f02b94784e25158c088fbf24a4417a4d509867794c23a6126b71b688e612fbb67d92848a00ad608d22424b89d0e8cfc9d1c170a3db33b1aa75d153591e09550bd77966c200c708a2206ac861c411aace1d08b1cba0656e97a2cf052a5e1cf2ae1ec025df2f1080c26fbe4f3832708e007d8f8d85bd5ee15),
        (0x4a04bf4e75e7e1adf77b45548380855921ac400df7ab12fee83c94a035b5f3ba7515ad1709d7e916afaea521a709ec39a59b9c080db123aaf11a550f8f87b4c9a3d97f13c89614fc3af5bbd7cc2c47c7fabc1bbc946f119a42f6870d895b57acc2a20e47c6e802b03b9c55e27a60534cef628c21d95,
         0xca200000,
         0xc0f2f1f884bdb185e7b1858cc89ab0e6017066192330507c30250f0d8f48b45aa420da8acd7dd453727349d1865edf638a782996175322936d441768733c029159f8506c0ee9399bf39cdccc2aae7db381ccb7bbdc94e844eb47c2a6fb76db04744364b9a34de1c2032a2e5ddc027400cafec196c42dd14,
         0x399ae4d814fa21bbeeaa32503075fb6c389d18b19742429698b3b1613c9b780ece2101ece35247d1b4b72d982e31b8aad6b2ffc9a3c1d5b2befc4c63311b916820b674bfed8ad81eea6ada8c42bdbe26d36fe05183fda0f362079006fe78c845bce2f757a03d639e92e76a348dbc8a7c1cd6c9da1d17a8e),
        (0x5abb2e91d520378c2a4a248a39bc712ca2f93d99d27601b05d48342df334fca65417621ccfef325b7126375e56c8ee6f3880affd8cbdb3a45eb92b4bc8ec1e6997649665f0ee16aaed9dc3bef493b1eb0ed5bae883ee84cff8165e1e81fe7a07c3afd44bcedcd3641eabab7a046165910303,
         -0xca200000,
         0x1def8673346910c82d5f0297d3b96f5436472ecea75f035af2ee9b0e47ad2e91378edd76125948f57d127df62158047c8737c3d935e970f5f21bdcf2874c4865983a82116bbcdcc4fa0bd81920fa033bb69419aa2d013c2d1a148d470b944687a4849a1853bc24b03b4ae33bd6d7854e037aadd7797,
         0x22828c2b3aa6e881a7598236e3a312b94494f5efdcef68f0bf4ddcf1a82989cf8ac4e05dd84e3cffcfc6ad1b5c40d3b58b0e4ea09780d9f01da8484d1c2c9539792db1fd93b9f939ffd4ec6048f28d95107ecf32d9626b56e8fc63584446508650d913b64b099967ded976f362f878e66131fa83c0b),
        (0x8fa7bad3df8d5d06eb53981f1c8625478ea075ee05d0db4665dc51693950248fedb5bdff2eb0a77b807584c2a4cd7240320bcb6e6903721c5c5e1032de53c63faf9e5fc232285e2b686dbd81e2f623c53dc5f42a6f8aa8a07a14993a4465fde0f5654f46789c7b25c96f04c59,
         0x160dd64422dfb28af5731f32904a23916bbf74015a410dad85b63a91812c9d96a56f06f50ed9be3d61d1141e32d0faf6870a36d64c52f9511c4ca689e321bf9baa04f51ee035d346b0d1cc04a966add0be6edca1d79d1c37d24fd9ef5dbfe38ed5a8f7e8ef5c684de474f24a76ec6192465d,
         0x3b0f4ae482a748409ab46d72179eeb29b9b55a55fcd732dac17c7ae84d2a9aab50fb1da1f7a4b259420b9de49681475501c90dc6072ce68fe7e8326eb9a4e884f79e590a78d1754c3c728652919554b444415a15ffac88a36dda7024be4ab6bb0d90dc5f2e762174e58906c6c4478e4d4b91,
         0x2b1ccc550fd0dbe945671380841705d65ab8bb083e5148ac4337e37918acb6226c5341ff281d3f4fe584ad200eb86a77ada50ebdd79320fd7e6eb690938e2f498a45ffd2c748f7d6b6906330556f7ae9e5bc00ecfc9cd3141b03f85a7b3c044e61599458019314b47e1c9613151d1e233087),
        (0x345d1ffdc448f17f6f68949508bbf541f970816020027fd0c23baaf2121c9edba3090aa3524a01969c96755498910e31820872110dbe2e22a607595529ba89491984e46501b1fe98c730c7dc41d0f93755bda3e2af5e16b69f9a94d3a51c87ac18a2d9acfb5954654441d,
         0x305acc7a5a49eb07db6b823de39fe16dde101a0616c8b3dd9b31861b641c8819399a3060a78c8b13da0df0b6a46da7a9a80a6f8d8df1b7fa029a17fa71c5ac26a60de11a360671f13c4f4d02e7cdc8f0fc869f0fbfa24afceea938643d9ff88c59af2afa33e28a9f2c7e38c64,
         0x50f062e601e06ea9c46f034488091db3b2086278ca7e6a31a267b818ca150283263175bd0bdf0c527238f47e2d1c42b3e81e39fc39de090815acae05a084d5cd793aec8225d5ac857804a9dc9f584ae38ca592adda9d50fe9c6d709227fe0594eebd196fb91074e451f615556,
         0x83ae7f7db0a94a136eb633ab85a0af4a90ec5dd6a857f347d6653f1da5e69fa461f2fe498a83e7e8672d0a51a7ea54fb745c0d69d4fb3dacf8a3e1cec7d144216a03dde0227f0dc33c333163800c2f2dbdcdfe112c0186ae823e688785caf2eedf048225bbb7c1ef73fc94475),
        (0x1cf227895e23be873db6ebdc3104334f446f25b81ee46bb9c43cef03d4b3e501fc0773762775998f1a8123801e29e308aae5e071130bd90f9d6c1bad21dd56e4941ecdb9d52a5e8e291761d53cc3a381a15ec4c07ccab05a9e31c50808c85da0192121108c5478a9,
         -0x31463a3,
         0x302bd4b2355c1e2d605657df3f1632d179eb2d0ef52d7b38d8b9deb66936e6a96bfaee1ef377cb315e7f89e8b36369fe8f4d945e11bd138c003efd522bdeb72ae401f428e30a56901432803d9d3005fcee283f6ad30e5aaa17b7eb67b565e9ca3155ef469900d64254be9,
         0x2fd6cf731220077c672ec72be34662192ef52d9782a5d0545139eda6053c518c915bd76fc2cbb2045d7d54a16e4f243d47095a2c791d06563425f42e679faf07d7514ee6da9c283273bf33768ee7ccbcb07de1b121839b8eb120cdb3367dda54a8fa01acb9698720c2064),
        (0xfe8dce75b649f5fea21f2b6fa73dbff5b594d443f1d3ba5c42b59a42b7f7ff09a0cf0e3c521f3a6052c242c469d5b255f664f564a0bc625c607d135cc3188919ddcf36277c851ca4319cb45040d9f7c6ae93626aefd8f7f627b1c13963154165c5dfb7bb651,
         0x0,
         0x84db03e1a270281a1b7d3a047af8f3001f8f8659a78575cafa7239d3add860f86e41309c14ef747e6f2d644547d37bff0383b3b28f1e47a0464e3d020168330075e9a84dcc4f99ecd62e81768c3ded273bae667a89f96b14982b333e3e3c6bf5aa20a577464d3ab,
         0x3757599229b40ec64cd8d99bcf2f6db45a07a6bb505e3b189c780e0bf7ecf7f77d76a97a67dbcf8340192a88c6f57b5ec510ce02ca81ac9e89f63eed6b2d6f9e2bc974c06a42cdcc23b5b7cdd482936aaa878a4ecb265af4765332caf8eab386212240a55b867fd),
        (0x848f47dbbcf30dc362bc087967f56eeda447c000d355ea590c0033d20866a46da0b4626774f7f6473ae1e183a07f67f7f3d8c0d81f6e9ad1667457c48ac7128a206515dd5d58a86719b7462839a68318457d13f1fb8b908e4b1e24253a37383f7aa63,
         0xbfbe10e03b3eaaaf44bcc9272009fc440183d16fe18c3a49b4cd02805c820f4d5d85423e48f944049ab2e611d48c04a7cd4f8d67c1ef47c1df0b9a024f6b03beeb67e241df7f8c493a154825e023a6216fdfaacc851d207dbf52ad7624a7a26f3adf096f35,
         0x774e855a62b001c1f09056724d7c19e902410bea17ef88d51f7cf4d15fc83caf6a2b556371135c98a6d24aa1aad543d94240235028e36439a6fe46fb0be1f74ddcceaeebd3ceb39ed4babe9e44e84539346b93d035cea67e40989e6e9eb16e0b46cff82f70b,
         0x204a0b7dc2daca447c23af860fc3d76e4813e1b1e19670c729713ec5e335d8af3df7c4fb2c033032906b375c5883696514832df28f54c4305b7f3d40026d8ad05e40fc53504026e00dc137a7e82ead8d43c366383fb4939ec5413090149a12d98a1f4f9f769),
        (0x144e92ea26e185795e062fa9ee720d82479da8a33ef65bed79db21917d681a5f04983838da9d20c98412b6ee89ca0b18b1a33e2d65f2b28a1db8c1b7514ffec1e95bd4eb06923b0fd8bfa9e8a20385a851942377d0e0377063a243,
         0x2490e95a30b967f7903a849f6768aa0defa5f303d11e34ec6572d1a242894b696e7d4efbc9d12e0eccb6fe2a49f2195fe2f78c59f3c40f32c39082be2496559f83664aea3c606b0bde165675b9f360b27aa34d95a99482ca7ac80e83479689f216d63,
         0xd625758dbbd562350e7c540eae2cfa9afaf4f1d210f9cce2518925a226eb2be048f0b914ae286c1a169096d347757f9199b7d9de99ff1447a1be6eed776040afc5b2e71eb16fec3fb05fee306a75b5274a4d2b865e83be9261c2115f96e55bba3b24,
         0x1f016e1812e05f88968f15505bbae150f1116d68b2cb5c594ef551a247eb33f7ec4e3860cb273e947771bbf4ddb5ee60be3bd7b9c9b9cd19ac660d4bfd3457d11711ef5610b694c4f127be28f10e4bca8776c6c6b8e161f2208f18a994cb83433f31),
        (0x132eb2f0c235b6f1d6957edf928792e3473258aa746b14f5844e5bf7e5867b6a546103413c1e2c4108877a52422c1f388d54d71f72f761641bc68392245fa695f2aaa62031b7b0f965a5e93b3a45ce3f01bc7fb3b43,
         -0x31463a3,
         0x137cabd093be142e9f70b81724421feb72e539f570fcb38f5813d1fb3fd4e36c8968975ffd69054c52ee0d83e7f0bfb72a1e76198730a885d40ecae11881810ad82aeaf153e8cdc9fa1686ac488e7a23dd8349685c03f25d245e76,
         0x12ae2777aa00192da27eb7f57475aa89ce279bb756f3bd4bf5c141e1d3e9fde30c6b66adad10e3b46f628c4817a8fb30107be7806eb2c97918b5d81213a3fd6b90145acf0e69a5a380fcb13efb249df4f5f7b8e7c2ae8b2a9f0516),
        (0x43b82a6b0e7ff2ea3342d322eb591297a8c668a984f2982a5f53533cfa0e19667fbd15bdab7dd2a29160130146756f91318292226ac2ee875ed18cf6d088ba8c02a94b58aebdc0cca2a01e9631545f41,
         0x2a8c062bfaa61554e4b6650511276755d0f91cf4978d626cc366dfa6d219218a2e1f2b28736ec4740d78e71f1b3e5ffdb3965f96415d6e53c00a31e3a6af2ca86e857204d3177f0600b53a646b5659a254c4b50d06,
         0x926905e9bd3976091fa930fc5b0917f4b9485c89617eff3afbd02b434bdd553aafaf80d29f3d86bb64d69938385cf2148784d81c71696ce9e4d84d90f98ef0e7c7fc316bfe080853d2b91d1bf8fb517c7cd2bceb68,
         0xb8c094666c8fc7c8960e209579805042fca5d62c0f4e20ded0d2400f2d812492d1b3aef37f5df09361c824c1846a14ba5ef77c34c523c3b9d0879e1be2a80437f1425445cb06af6fefa5f9272bd9cc63449c6e6943),
        (0x24611aee012ef50797378fb2435ce9af29104801744192b9b2231e486b08d218554f1c8e21d0744fa417198e61320bd1a48dbf28e11c155341d5ed3e89151e237f606cf3ac6c0308c9e40c202b51,
         -0x20ba20a3b0a1e1fe2f31b1ecce23f3ac8c4041d493b72b7e7b446724d4a84809709c40ba123952b5283f1d1f3b3cbc369b1ffb5bc4c9bdba671daff3a3217a948d6123fa2c7132279d4aa58ff09333c7,
         0x20af858e79257ae11fdea6024d21e4184ea123a0428e039add18934c495e489ed555c1a98aa3b45fd781efe5eb1d183e00dd6003ab709068be057d6ce718a9cd36085a17c15fbbb2eadec5e42ef6527c,
         0x13d5b2a80ea1220851821dc677ceec8894f20c615a7935e0a4db6a194c567c353c7d8c3af165f5bb5fa254d4e3ec270c2e2c34fef43aad1bb37739fe87784f8da55727f2c27d04fab8f6c5db7a867a37),
        (0x287c86fe90976bb97daf8614a9c91ba9946e34f1bec434195ca2c6e12d11209455d1cf99fd3dbd69a882b8e62648913cba7a53f8070b72ae33b43afbb65333108152c9934c8a0f,
         -0xe9f0823cf56cc486add83e9703239cf8c14f1a6a610355490a0c9c953bf6a816fa2e4056b9e7bee55f2061925288aad30cdd77de3903ceeb913875e9c76e5cb6ba99d0df5b7d40e677a5f364384,
         0x23eba7d544bc565b4ef72c651fec87fdb482607857a55943e46152f07290a319b450fbe869c1c9e25b56b543eb412f4b78cd21229324bce53890b1e2f9f876281589fb63744789037009f86dfb4a,
         0x1728f9ffe52489aa00386a76c5ac1ce62657da04ae48e2ec11e2707aeea20211effdd6a92aa101c5c7c671d5a06622406491877c5625e93c5a045d6440780336bd986b1d354a82d8474a1f24e4d0),
        (0xe652a4f2257f8ca7c5529fbf819fe752f161e33d20cdf52f91d6e88f3944fd9b81d16a17b503399af1076f0b219b662255ad30a9ca9c5099795eea21e5828b8f6cb7210ecc9f,
         -0x12c1194ff349f4b10d3514bc9b1e421bbb7a0060aedfb52a48d8fdd3f2c376cda5306dd705d993cd6d00ea8d56b7f13fc43d6d610f3fa4747f75230b6879aa2d4a8b96c0806f78,
         0x1b90f82f39e3b6c1f83043efda97858d65df8fe2d7d6014227e31c2f1496b11d984b5d7dc0cf69810113d9637d0ae18705659da5ab1c3604688d723b02c01b461f6c6e767cf607,
         0x26d111dc8514503ab9ef752da80967a16c915a2ce86702222986312e3696ded33800accde95cb4e659c6b2768d4057bbad0a28464024801906693cecd2c96aa115a6416f7ad819),
        (0x7e2c55b4d5d3456a40e6f1b9640b9cbb7787359e1a9b1b17d40488b49018060ca9c5b322234e7c6d8340bdbced449928dfc5e568a3eb246170ac45945a3846d6bcd0fd5,
         -0x41f265ba227ff14c49e8e754618e445a3849610b6b6476198f14d6cb7b62a84519fc26780368976b9aebb6c8dd2487bc77816699aecdcd3ec0b7b8b44882b77d128a4ed13625,
         0x24c0e9af8f1587aa7995168ca56470624ca47fe94a533ce453df41c3f38239b4275096814a19bebdb885c535da30e7c25fecf587344a26d3053f0ffcf867abffe0813c34b0f1,
         0x312e0362274811534d70a5ec38d3448e0e633bb3884b30f1faf83c5ed8fa0f07b5cfde78be3f26c074621e720438a59109d42daaa716b2950aec3f003cf8a03c9a86aaf193ea),
        (0x6f090905b9b6a5e22df8ed6f43414a5d81cb2f717fca5a351c7536b3931ceca0313dafd5c08d94b4ab59c130b645466181e2f8e33cd6a1b331bce322435eb,
         -0x2096c25bdf000000,
         0x53bf7d42e2b7afa5d553c46475d95cc72214dde304992909b192bab93b4dffb493f063e649d1a2018b63fcf78bf86d955db4eb3b7ecc9ca3fceb7d81f88f2d73192f260,
         0x1864bd285218c4dee8311a277fc36190415b0522bb448cd649969c7f43af9d561c860ed399dcb096d74bce3c80451e82179c4e28598af754be04c9864ac51724c50e33b),
        (0x134f7c00fee81cd96c2b4aaf2d167c3cc8a8e6dc163973dcb709412a5c5e12d8268dd2852aedf0901a48616117cab2a3c473e22d3fc74bd01be8ff4252cf,
         -0x2096c25bdf000000,
         0x51c5e78730c685bfe25df06aa05288c0e0f5241806a7238ab42a7c2d7b5a87025dc74947e00d9c960b93dc57815d35b7c52f8e4f92fa2134a95736864dc24,
         0x61e2889eed0a4d8419cd5d4b9b2011659b9b6c9a047e1119d226d507a3747a6619e0cebdcc5604d449b373e67e909d0e31fc27cdf85abf902267e5f7172bd),
        (0x4d3df003fba07365b0ad2abcb459f0f322a39b7058e5cf72dc2504a971784cbe31d06dcba9fb75e085b13312fdc96fe8570e289a998ab37d50e61bbe199,
         -0x3618513391d50f73b93b01b6a22e142499867d83cac14273b57e6b8d5e164c7e20f9d6050bbb27230f17acdf16f699c23ac37c8c2cc5f868cf0ef066d95,
         0x4c12719b7e54e5376ec785bd9e9c08b007d3528dd87765d2921d93aeae1f0fe1b76c7288cba6ae312abc9ba2942c0a67032253fc18d851e9b333ac69d3a,
         0x72e2df00daeb03b596f66b1223dab9b0b796cb8a59567427eb723e323634254cb162c561215082ca3715a8015a5316e545e2a3b4d739138da90a3242c6),
        (0x269ef801fdd039b2d856955e5a2cf8799151cdb82c72e7b96e128254b8bc288c5dbb135527ebd1e5e0da32fab9d24d807a4bd6d775bfcd31bbe3765eeef,
         0x28199c9998fe619eda4420cddf1f1367e7a1fe8529f8e47969e5434e19d47bb460aa354d4c0e25f125177557c4a101e82b6c6bad58fcb3da15876106ff,
         0x244747b6266902b7696bd3c122d3ee559b52d4e340051e1b425793c425f934e6248e7f268ffa1595bc1fbdf2d95b9851056413798f8efc3f620c3ff7f65,
         0x32b7ba500da80fad075a4e58f0889fadecb37f9e2fce224a1dc9a02b8b5c252aec35b3e154ad11b5b92cbd839f4c55ea937fb7fd62275c87764e1f968b0),
        (0xede1c7d7e94aea82b3ef9366a51373b80b3511e7a9740f3d8c2fca9a9480d426c3a93f4b2e522096b527d87f5c635cd007e40d4916d472b29cdd7385,
         -0x223d1600000,
         0x1346ab007f2f64beb3478a9fd8c081354af1eaf692cfa3cc20c9ec0f31c6e3c65cfc1aa8b1d85cd81f9c2789ece284b38ec14dbbafc0c92b814fe77418e,
         0xf8c0604a3890c3ca437a2bd9fdcea4014acbfe0256b88a423d224247944b6ce80a31c86e116aa90cf4a42f634ffd5bc3aa740c1da778baf7c07c992a47),
        (0x579b616872538f113cf20fc94dc1c887a480f4d80f37dfbee39e3b7c21c5262432e3fded1aa3d7216f85b6b7738db22e524f699f075d3d144d,
         -0x2096c25bdf000000,
         0x78a9721c7fbcb5094938a1d620c2f4d274418a90acdaa4f4dd02cb8f16b4bb84b1ab48cfcbe2eb518a3659cdac49c8bd1e67883bc394efc864ed1558,
         0x238134477f9609fc65d323de9dede649e3c4ebb816a4636b333d2c723634f267bdc9d8ca2d364479180269fce5d88106d9f9827d4284ddd9726f5c9a),
        (0x3be2b6e355cc604ae09b7d4164a1f4fe52eabee6e20a1e2d8b3b91c8785b76820cca5b359c914cf6fb9bd90666ccbc2b96ff0e6163,
         -0x211e11b972577b6071ee64f25d61a7115f6ca3b3747d47e35566e036181eedea7dd6ad227ceca9f6e187ab23ceae0cab55587b984aa4cf0ee1,
         0x3b862ccc545049aae7e37346f73b0a55025fb897a3e46d9917064197fa04ae99cea0c5f3fd5de42a3bcd2e6e5baf64ab30c39b7901154259b5,
         0x48d82dcd002c098b0c1123bc82027459de60b71ef9e576dc6642595a95c0f223233518579ca44d24a60d438c9cab8b3e53eff5b87b9f583d01),
        (0x1a337c7330d425cf6821bc0125d1e4583980e4263a78c34041e4ffd024d8497b6413125fec2328bebe1b93266118a73432d,
         -0x127c6e3610eb2241783dcf3c3a6197c9b5286acabbcbf440fe7ea96b5edbbeee6439d082b9755df97347df7a2abd3723f4a354304,
         0x89639039c36a5c5489a3a20e538628821a422a153229971bf3421250c39b57adae62371fdf5a4dd2594477c808fa2616fbae764c4,
         0x2079cc972270382025bf1df968b330f111544ed296c2c5d57b392b87194d8c85bc1dae46a6e233da4490b329ae5c6a01dd17a2c3c7),
        (0x1ea9d3c521c239d740df1c9e88e6886e1c33ab3f8b9bdde6c9641ef0173ec12adf00ccf257b150f15fd6b2a20d,
         0x2a4e6dc6bc9d9af045c4d37be527cbb9076b12f60ee51415d3c5ebe7ad4edc21d5fd666773b0b99da0fa12ca7c341d3e19,
         0x141b65c4a114de7d3adc096c1302bed1226d9f2d7b3253638c7514453b3e5121870bd1c6f3f92da4938245e37ed1d32fd2d,
         0x25f2f3d4389da55d5d2f373f1f36415efa106ddb4ab22a34af5c93c0d9a5546e8c7668f54c766a4cfe1231642a14af8ff),
        (0x9da7ce893046bb824078c1d2205365ad5bce9e5a4f448d98799d22040324b234b961e7cc1ef3992edfe75,
         -0x1,
         0x1169fc8e56f2cba8e716d13903b123b5cf8442097134f510abc599da6ad53a68fc4a52e545ceebf7fb799fbca3,
         0x56954d1527a8bef197da576d8ca22aa2f92d5c9762467a7786a217491b040fccd185be235d8ec934a01453622),
        (0x8fb794943f8ce5546c657a5137d52cedda5d0fcdeaf9cddd02e3f6a7a1fc5a894afaf6089ed6df107,
         -0x1f204e306773b9c2102eba4ba891879ec80a330b2774c0569e2e6e0ab617583855d27692d5506492c4ffe,
         0x16124b13572148913713873bdbc8478e63083b22b6a3f2ae5b785abb3ee5696e0400e950b03868db6694d,
         0x15940e63730a0e62c0e919631487f79e81e5487b587c5c5bdec6cffb0ebb60a96d09a2b830fd2fa0d877c),
        (0x104e1d49ae872201a2afbc3a0040cd33356b66f7801de271f0d2fd0ccdd50f1d67c8c93bd9ba7,
         0x26f8a6e717f3785e8cd31ba64f8179222acdbf438c89de427e9402065c139dd0d5cf8a81a328ee80d,
         0x630ec7099ec6930d02026143a6cd3248f7f85a368c397af6dd12fc02a1a3d60bb0a79c23f8e3687f7,
         0x4140db8d82037bf18f95c0ee8d36b275d26415810d3c7d3487a929c3a70428310a2fc5bfe67cdc1a),
        (0x2075073bb0a6d97f75be737ee2b22ed27dfd437493f5b71de73254eeec39d1d1cf62ffb,
         -0x31463a3,
         0x144b1c38f4ea487bc1269f608cb3a60373fa193883b3437856a07659f7a39a63b0b3c6742651,
         0x9017994e1a69827fc80872140406da67eff3f8fadc77ab3a44c53bfd2b8c9e6fb5223582981),
        (0x464c94200533b4eee8507058d331c14fb2d3498564d8b606c6bbf553bbc24c8d5e1,
         -0x8f8e000,
         0xabd185c096869d7885b00e4626d225e0959f89dd3cd35e217f11b7dfa30357ab61f5a0,
         0xec8af2860caca0bd877036a69e56bfd1cf64a3d9d7b9ac1d38a025c706eb91ed9baf0c),
        (0x33e6cf362c814a0273ab27b6d2e31f145f8166c619df4287cd203f22bbed,
         0x1,
         0x11e9a551a58d32e868a256da30c087eac8eb0b41acfc663b263221460160ef8c6a6,
         0x43064ce02d6f930028cdf91305410f5a043e948b39500f1752bae02ce4ce5737e91),
        (0x8ef133589a9f86e80b08527b9dfb33a1710c3d641dcad9,
         0x0,
         0xe241caa26b4813e37371cf53e45588f82894bb65840cdf7476605615d29,
         0x1709ba6f43c69c3f7df4b0bd7e497db149174cfcbb720373bbd70b31c1f9),
        (0xdca599d832017014a1ba3f8916184087eb18b,
         0x0,
         0x4e4e74e4cfaec8bcf6e077cf7e9c65b7e87e041276c68b,
         0x6d86b00adbe272d8036ecdd60323ed170a0b40634cc967),
        (0x1835d182f1c25578e0220af9,
         0x0,
         0xa072848ac17dbf0787aaf865967f7e0de1a26,
         0x7f17aa1e41cf293c4bc250841ef357cc6248e),
        (0x14a3fa5622de80373,
         0x0,
         0x131f35ec16e0dab34af18f1b,
         0x4486e4edf162736b02fe4d2),
        (0x22103cf44f,
         0x0,
         0x6baa57d4788a756a,
         0x8483a7bc3c31854f),
    ],
}



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tables", action="store_true",
                        help="also write both verified CSV tables beside this script")
    args = parser.parse_args()
    run_face()
    run_cyclic()
    print("Cyclic  F=3,5,17  joint k=3 all=1 primitive=0  limit=3/680")
    primes = run_weights()
    print("Weights  17984 primes  Fermat wins=983  w>=4 wins=66")
    run_stairs()
    run_mirror()
    diagonals = run_diag()
    check(digest(diagonals)=="8c5a78fa64bdc5de8784cfa00f0416b143ee9a4cd09fb8723176b7889e6577d3",
          "diagonal table digest")
    run_cube()
    run_sieve()
    for filename,data in (("primes_200000.csv",primes),("diagonals_500.csv",diagonals)):
        if args.tables:
            Path(__file__).with_name(filename).write_bytes(data.encode("ascii"))
        print(filename,digest(data))
    print("PASS", "checks", TALLY["checks"], "traps", TALLY["traps"])


if __name__ == "__main__":
    main()


