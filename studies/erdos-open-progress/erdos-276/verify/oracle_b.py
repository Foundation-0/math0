"""Independent exact arithmetic for the safe-prime seed. Use Python -I -B.
This checker certifies finite claims only.
"""
from copy import deepcopy
from functools import lru_cache
from json import loads
from math import gcd, isqrt, lcm, prod
from pathlib import Path
import sys


class BadCertificate(ValueError):
    pass


def require(condition, diagnostic):
    if not condition:
        raise BadCertificate(diagnostic)


def ticket(n, m):
    """Compute (F_n, F_{n+1}) mod m by reading the binary digits left to right."""
    left, right = 0, 1
    for bit in format(n, 'b'):
        even = left * (2 * right - left) % m
        odd = (left * left + right * right) % m
        if bit == '1':
            left, right = odd, (even + odd) % m
        else:
            left, right = even, odd
    return left, right


def at(n, seed, modulus):
    a, b = ticket(n, modulus)
    first, second = seed
    return (first * (b - a) + second * a) % modulus


@lru_cache(maxsize=None)
def trial(n):
    if n <= 3:
        return n in (2, 3)
    if n % 2 == 0 or n % 3 == 0:
        return False
    return all(n % i and n % (i + 2) for i in range(5, isqrt(n) + 1, 6))


def primeproof(q, T, base, k):
    # Each prime divisor of q has order of base divisible by 2^k.
    factor = 1 << k
    require((q - 1) % factor == 0 and factor**2 > q, 'power certificate')
    require(pow(base, (q - 1) // 2, q) == q - 1, 'order modulo q')
    # 2^q = -1 forces order 2q at every prime divisor except possibly 3.
    require(T == 2 * q + 1 and T % 3 != 0, 'safe-prime shape')
    require(pow(2, q, T) == T - 1, 'order modulo T')
    # z(T) divides 2q but neither 2 nor q.
    require(ticket(2*q, T)[0] == 0 and ticket(q, T)[0] != 0, 'rank of T')


def rotation(data, seed):
    M, R, q0 = (data[key] for key in ('M', 'R', 'q0'))
    require(0 <= q0 < 2 * M, 'representative')
    # Multiplication by phi in the ordered basis (1, phi).
    a, b = 1, q0
    for _ in range(data['shift']):
        a, b = b, a + b
    require(gcd(b, 4 * M) == 1, 'denominator')
    require(0 <= R < 4*M and (R*b - 2*a - b) % (4*M) == 0, 'trace ratio')
    require(R % 4 == 3 and (seed[0] - R) % (4*M) == 0, 'seed rotation')
    offset = data['shift'] * 2 + 1
    original = (q0**2 + 1, q0 * (q0 + 2))
    require(gcd(*original) == 1, 'published pair')
    for delta, value in enumerate(seed):
        known = at(offset + delta, original, 2 * M)
        require((known - value*b*b) % (2*M) == 0, 'shifted pair')
    # Euclidean division independently recovers the least CRT offset t.
    stride = 1 << (data['k'] + 1)
    h, low = divmod(seed[0] - 3, stride)
    J, t = divmod(h, M)
    require(low == 0 and J == data['J'], 'search parameter')
    require(gcd(stride // 4, M) == 1 and (3 + stride*t - R) % (4*M) == 0, 'CRT')


def classes(rows, width, seed, q0):
    hit = set()
    period = 1
    for p, z, r, published in rows:
        require(2 <= p <= 10**15 and trial(p), 'row prime')
        require(published == q0 % p, 'published residue')
        require(3 <= z <= width and width % z == 0 and 0 <= r < z, 'row range')
        require(ticket(z, p)[0] == 0, 'rank multiple')
        # Any proper divisor of z divides z/d for some prime d | z.
        for d in range(2, z+1):
            if z % d == 0 and trial(d):
                require(ticket(z//d, p)[0] != 0, 'rank minimality')
        require(at(r, seed, p) == 0 and at(r+1, seed, p) != 0, 'row root')
        period = lcm(period, z)
        hit.update(range(r, width, z))
    require(period == width, 'LCM')
    require(set(range(1, width, 2)) <= hit, 'missing odd residue')


def wheels(q):
    require(gcd(q, 105) == 1, 'wheel multiplier')
    for sign in (-1, 1):
        # Depending on sign the residue mod 5 must be a square or nonsquare.
        residues = (1, 4) if sign == 1 else (2, 3)
        possible = {i for i in range(105) if (2*q*i + sign) % 5 in residues
                    and (2*q*i + sign) % 3 and (2*q*i + sign) % 7}
        require(len(possible) == 24, 'wheel size')
    level = 1 << 410
    # log 2 > 2/3 by strict convexity of 1/t between 1 and 2.
    require(2 * 410 * 2 > 5 * 3 * 100, 'sieve main term')
    m = q - 1 - q // 300 - 4 * level**2
    require(299*m >= 298*q, 'sieve tail')
    require(4 * (2*q-1) * 125 * m > 88 * q**2 * 11, 'factorial estimate')
    require(88**298 > 2**1861, 'exponential comparison')


def rough(q, bound):
    H = q*q
    D2 = 1 << 840
    # Strict log 2 > 2/3 gives G > 224. For i <= H/2,
    # four classes modulo 5 cost at most (4/5)(H/2)/224.
    require(2*840*2 == 224*5*3 and 4*560 == 5*2*224, 'second sieve')
    # phi^10 = (123+55 sqrt(5))/2, compared by squaring.
    require(5 * 55**2 < (2*128 - 123)**2, 'golden-ratio comparison')
    require(q**4 > 2**3600 and q**4 > 10**1107, 'prime size threshold')
    scale = 560 * 36000 * 900
    cost = (scale//560 + 14*(scale//36000) + scale//900) * H
    require(scale * (bound - 4*D2**2) > cost, 'joint avoidance budget')
    require(H > 900 * 10**551, 'rough term count')


def index_estimates(q, bound):
    """Finite arithmetic from qadic/EXTENSION.md, excluding hypothesis (*)."""
    H = q**2
    E = 4 << 820
    m = q - 1 - q//295 - E
    require(bound > 3 * 10**551, 'cover lower bound')
    require(294 * 295 * (1 + E) < q and 294*m >= 293*q, 'strengthened tail')
    require(199*293*500 > 88*100*294*11, 'uniform factorial constant')
    require((2*q-1)*500*m > 88*H*11, 'strengthened factorial estimate')
    require(11**7 > 8**8 and 88**293 > 2**1861, 'strengthened powers')
    require(1861*q > 294 * (6 + 1860 * (q-m)) and 11**4 < 64 * 4**4,
            'first-order size comparison')
    U = q << 14
    require((q**3+1).bit_length() < U and H**2 > q**3+1, 'stride exponents')
    require(2*((q**3+1)//(2*H)) <= q, 'small prime hits')
    require((q+2)**2 < 2**1862, 'collision numerator')
    require(3 * 1862 * 40000 < 2**14 * (2**14-1), 'uniform collision constant')
    require(3 * 1862 * H * 40000 < U * (U-1), 'collision budget')
    require((40000-17700)*H > 2*q*17700*40000, 'rounding slack')
    require((q*(q//295) - q - bound)*40000 >= H, 'retained terms')
    require(4*U*H + 2*q**3 + H.bit_length() < 65540*q**3, 'index exponent')
    require((q+2)**200 < q**201 and 201*3*295 < 60000*4, 'conditional constants')


def rank_budget(q):
    den = 300 * 512 * 511
    num = 512 * 511 - 300
    require((num * 25000 - den) * 17910 * 5 > den * 25000 * 7 * 42,
            'rank budget after geometric and harmonic losses')
    require(num * 17910 * 2 > 17 * 7 * den, 'rank depth bound')
    require(q > 2**900 == 512**100, 'hundredth root threshold')
    # Taylor lower bound for exp(7/10), scaled by 4! times 10^4.
    total = sum(c * 7**i * 10**(4-i) for i, c in enumerate((24, 24, 12, 4, 1)))
    require(total > 2 * 24 * 10**4 and 12 * 7 * 5 == 42 * 10,
            'twelve times log two')


def bank(values, period, fives, sevens, sums):
    # Recover each rank independently by removing prime factors from the LCM.
    pairs = {}
    for p in values:
        require(trial(p), 'bank prime')
        z = period
        require(ticket(z, p)[0] == 0, 'bank period')
        for ell in (2, 3, 5, 7):
            while z % ell == 0 and ticket(z//ell, p)[0] == 0:
                z //= ell
        limit = 5 if p == 5 else p - 1 if p % 5 in (1, 4) else p + 1
        cofactor, remainder = divmod(limit, z)
        require(remainder == 0, 'bank cofactor')
        pairs[p] = (z, cofactor)
    require(lcm(*(z for z, d in pairs.values())) == period, 'bank LCM')
    for s, expected in ((5, fives), (7, sevens)):
        actual = {p for p, (z, d) in pairs.items() if gcd(z, d) % s == 0}
        require(actual == expected, 'bank exceptions')
    for subset, (top, bottom) in zip(((2,), (3,), (2, 3)), sums, strict=True):
        scaled = 0
        for z, d in pairs.values():
            active = [s for s in subset if z % s == 0]
            if all(d % s == 0 for s in active):
                # 2*period clears z and the possible extra denominator 3-1.
                add, rest = divmod(2 * period * prod(active), z * prod(s-1 for s in active))
                require(rest == 0, 'bank denominator')
                scaled += add
        require(scaled * bottom == 2 * period * top, 'bank sum')


def verify(data):
    keys = set('q T shift q0 width k base J M R bound rows'.split())
    require(type(data) is dict and set(data) == keys, 'field list')
    require(all(type(data[f]) is int for f in keys - {'rows'}), 'integer fields')
    require((data['shift'], data['width'], data['k'], data['base'], data['J'])
            == (44, 5040, 480, 3, 39587), 'certificate constants')
    rows = data['rows']
    require(type(rows) is list and len(rows) == 30, 'row count')
    require(all(type(row) is list and len(row) == 4 and
                all(type(v) is int for v in row) for row in rows), 'row structure')
    primes = [row[0] for row in rows]
    require(len(set(primes)) == len(primes) and 2 in primes, 'distinct primes')
    require(data['M'] > 0 and data['M'] % 2 == 1 and
            prod(primes) == 2 * data['M'], 'odd product')
    q, T = data['q'], data['T']
    require(2**900 < q < 2**930, 'bit bounds')
    require(T % 8 == 3 and T % 5 == 4, 'T residues')
    require(data['bound'] == q * (q // 300), 'bound')
    seed = T, (T*T + 2*T + 5) // 4
    require(seed[1] > T > max(primes) and gcd(*seed) == 1, 'coprime size')
    rotation(data, seed)
    classes(rows, data['width'], seed, data['q0'])
    primeproof(q, T, data['base'], data['k'])
    wheels(q)
    rough(q, data['bound'])
    index_estimates(q, data['bound'])
    rank_budget(q)
    require(gcd(q*q + q - 1, 19**3) == 19**2, 'norm valuation')
    bank(primes, 5040, {1601}, {764940961}, ((2021, 1260), (1103, 1680), (113, 120)))
    bank((2, 3, 5, 7, 11, 17, 19, 23, 31, 41, 47, 53, 61, 107, 109, 181, 541,
          1087, 1103, 2207, 2521, 4481, 5779), 8640, set(), set(),
         ((859, 864), (14, 15), (199, 480)))


def changes(cert):
    for key in sorted(set(cert) - {'rows'}):
        doc = deepcopy(cert)
        doc[key] += 1
        yield key + '-increment', doc
    for i, (p, z, r, residue) in enumerate(cert['rows']):
        doc = deepcopy(cert)
        doc['rows'][i][2] = (r + 1) % z
        yield 'wrong-root-' + str(p), doc
    for i in (0, 3, 7, 13, 18, 25, 29):
        doc = deepcopy(cert)
        doc['rows'][i][1] *= 2
        yield 'double-rank-' + str(i), doc
    for i in (0, 4, 12, 28):
        doc = deepcopy(cert)
        doc['rows'][i][3] += 1
        yield 'wrong-residue-' + str(i), doc
    for label in ('duplicate', 'missing', 'boolean', 'junk'):
        doc = deepcopy(cert)
        if label == 'duplicate':
            doc['rows'][-1] = doc['rows'][1]
        elif label == 'missing':
            doc['rows'].pop()
        elif label == 'boolean':
            doc['rows'][0][3] = False
        else:
            doc['unused'] = 0
        yield label, doc


def main():
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name('certificate.json')
    cert = loads(path.read_text(encoding='utf-8'))
    verify(cert)
    print('B PASS: primes, rank of T, seed, CRT, 30 zero classes, odd cover, wheel, bounds, valuation, both banks, roughness, index estimates, rank budget')
    total = 0
    for name, alternate in changes(cert):
        try:
            verify(alternate)
        except BadCertificate as failure:
            print('B REJECT', name, '-', failure)
            total += 1
        else:
            raise BadCertificate('accepted invalid case ' + name)
    require(total >= 30, 'control count')
    print('B PASS: %d/%d invalid certificates rejected' % (total, total))


if __name__ == '__main__':
    main()
