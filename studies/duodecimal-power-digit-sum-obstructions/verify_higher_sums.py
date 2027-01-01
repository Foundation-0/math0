"""Integer certificates for digit sums five and six in radix twelve."""
from itertools import combinations_with_replacement, product
from math import gcd, isqrt, lcm
from pathlib import Path


def check(test, message):
    if not test:
        raise ArithmeticError(message)


# A level lists the new common period and primes introduced at this level.
CUBIC = (
    (6, (13, 157, 19, 7)),
    (18, (80749, 37, 1801, 1657)),
    (90, (22621, 19141, 9781, 661, 61, 35671, 421, 31, 5234401, 30781, 181)),
    (180, (20593, 73)),
    (540, (306829, 39097, 487, 271, 109, 3889, 433, 69661, 541)),
    (1080, (2227777, 193, 127921, 2231857, 241, 2593, 15121)),
)
QUARTIC = (
    (16, (13, 29, 5, 233, 89, 260753, 97, 17)),
    (48, (157, 20593)),
    (144, (80749, 37)),
    (432, (306829, 39097, 109)),
    (2160, (22621, 19141, 9781, 661, 61)),
)
SEVENTH = (
    (14, (4943, 659, 13063, 211)),
    (28, (29, 673)),
    (84, (1885339, 17011, 43)),
)
ELEVENTH = (
    (11, (23,)),
    (33, (5999137, 886381)),
    (66, (5479, 1453, 199, 67)),
    (132, (20593, 6337)),
)
THIRTEENTH = (
    (26, (477517, 222379, 36037, 79)),
    (78, (157, 36973, 859, 313)),
    (156, (20593, 677, 53, 3247609)),
)


def make_tests(k, period, primes):
    tests = []
    for p in primes:
        check(p > 3 and all(p % j for j in range(2, isqrt(p) + 1)), (p, 'prime'))
        residues = [1]
        while True:
            value = 12 * residues[-1] % p
            if value == 1:
                break
            residues.append(value)
        order = len(residues)
        check(period % order == 0, (p, order, period))
        tests.append((p, (p-1) // gcd(k, p-1), residues * (period // order)))
    return tests


def lifts(previous, old, new, size):
    if old == 1:
        yield from combinations_with_replacement(range(new), size)
        return
    for row in previous:
        yield from product(*(range(r, new, old) for r in row))


def sieve(k, s, levels, expected_counts, expected_final=()):
    period = 1
    rows = {(0,) * (s - 1)}
    counts = []
    for larger, primes in levels:
        check(larger > period and larger % period == 0, 'non-nested periods')
        tests = make_tests(k, larger, primes)
        keep = set()
        for row in lifts(rows, period, larger, s-1):
            for p, exponent, table in tests:
                total = 1 + sum(table[j] for j in row)
                if pow(total, exponent, p) not in (0, 1):
                    break
            else:
                keep.add(tuple(sorted(row)))
        rows, period = keep, larger
        counts.append(len(rows))
    check(tuple(counts) == expected_counts, (k, s, counts))
    check(rows == set(expected_final), (k, s, sorted(rows)))
    print('power', k, 'sum', s, 'survivors', *counts, 'final', sorted(rows))


def valuation(n, p):
    check(n > 0, 'positive valuation input')
    count = 0
    while n % p == 0:
        n //= p
        count += 1
    return count


def local_checks():
    # Truncating at positions 4 and above preserves mod 32 and mod 81.
    for terms in combinations_with_replacement(range(1, 5), 2):
        u = 3 + sum(12**a for a in terms)
        check(valuation(u, 3) == (3 if terms == (1, 1) else 1), terms)
    for a in range(1, 5):
        check(valuation(4 + 12**a, 2) == (4 if a == 1 else 2), a)
    # At sum six, high exponents can be capped at 4 modulo both 81 and 64.
    for d, expected in ((3, {-2, -4, -6}), (4, {2, 4, 5})):
        differences = set()
        for terms in combinations_with_replacement(range(1, 5), 6-d):
            u = d + sum(12**a for a in terms)
            v2, v3 = valuation(u, 2), valuation(u, 3)
            check(v2 < 6 and v3 < 4, (d, terms))
            differences.add(v2-2*v3)
        check(differences == expected, (d, differences))
        print("sum 6 digit", d, "valuation differences", sorted(differences))
    check(6 not in {x*x % 11 for x in range(11)}, 'six modulo eleven')
    check({5, 6}.isdisjoint({pow(x, 5, 11) for x in range(11)}), 'fifth powers')
    check({1, 4, 7}.intersection({pow(x, 3, 9) for x in range(9)}) == {1},
          'first-place cubes')
    check(13 not in {pow(x, 4, 16) for x in range(16)}, 'first-place quartics')
    check(pow(12, 16, 17) == 1 and 16 not in {pow(x, 16, 17) for x in range(17)},
          'sixteenth powers')
    check(3**3 == 2*12+3 and 2**4 == 12+4 and 6**6 == 12**3 * 27, 'families')
    print('local checks passed')



def single_position():
    # Reuse the pair certificates with a single free position and constant 5.
    source = Path(__file__).with_name("three_witnesses.txt")
    expected = [q for q in range(17, 4949) if all(q % d for d in range(2, isqrt(q)+1))]
    covered = []
    for line in source.read_text(encoding="ascii").splitlines():
        q, *primes = map(int, line.split())
        if q < 17:
            continue
        positions, old = {0}, 1
        for p in primes:
            check(p > 3 and all(p % d for d in range(2, isqrt(p)+1)), p)
            check((p-1) % q == 0, (p, q))
            exponent = (p-1)//q
            table = [1]
            while (z := table[-1]*12 % p) != 1:
                table.append(z)
            order = len(table)
            larger = lcm(old, order)
            positions = {i for a in positions for i in range(a, larger, old)
                         if pow(5+table[i % order], exponent, p) <= 1}
            if not positions:
                break
            old = larger
        check(not positions, (q, "single position"))
        covered.append(q)
    check(covered == expected, "exponent list")
    print("5 plus a radix power excluded for", len(covered), "prime exponents")


def local_survival():
    # A finite test of the general construction for arbitrary moduli.
    for modulus in range(2, 513):
        coprime = modulus
        for p in (2, 3):
            while coprime % p == 0:
                coprime //= p
        period = 1
        while pow(12, period, coprime) != 1 % coprime:
            period += 1
        for k, offsets in ((3, (0,0,1,1)), (4, (0,0,0,1)), (8, (0,0,0,1))):
            places = [period*(modulus+i)+r for i,r in enumerate(offsets)]
            u = 1 + sum(pow(12, j, modulus) for j in places)
            check(any(pow(x,k,modulus) == u % modulus for x in range(modulus)), (k, modulus))
    print("local survival for k=3,4,8 through modulus 512")


def mixed_signs():
    for k, expected in ((4, 8934), (8, 3565)):
        a, b = 4**2160 // k, 3**2160
        h = a * (2*pow(a, -1, b) % b) - 1
        check(h % a == a-1 and h % b == 1, "CRT signs")
        least = min(h, a*b-h)
        check(10**5 * least // 12**2160 == expected, k)
        check(least > 12**(2159 if k == 4 else 2158), k)
        print("power", k, "floor of 100000 times scaled mixed-sign minimum", expected)


def main():
    local_checks()
    mixed_signs()
    single_position()
    local_survival()
    sieve(3, 5, CUBIC, (9, 18, 3, 9, 6, 3),
          ((0, 0, 1, 1), (0, 1, 540, 541), (1, 540, 540, 541)))
    sieve(3, 6, CUBIC[:3], (4, 13, 0))
    sieve(4, 5, QUARTIC, (1, 1, 1, 1, 1), ((0, 0, 0, 1),))
    sieve(6, 5, CUBIC[:4], (3, 2, 1, 0))
    sieve(7, 5, SEVENTH, (2, 1, 0))
    sieve(7, 6, SEVENTH, (14, 3, 0))
    sieve(9, 5, CUBIC[:2], (7, 0))
    sieve(11, 5, ELEVENTH[:3], (132, 79, 0))
    sieve(11, 6, ELEVENTH, (394, 465, 6, 0))
    sieve(13, 5, THIRTEENTH[:2], (8, 0))
    sieve(13, 6, THIRTEENTH, (19, 4, 0))
    print('PASS')


if __name__ == '__main__':
    main()
