"""Arbitrary-depth prime lifts over a 19-smooth base. See README.md."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt, prod

rates = {2: F(147, 200), 3: F(1), 5: F(171, 200), 7: F(1377, 2000),
         11: F(62, 121), 13: F(85, 169), 17: F(9, 20), 19: F(7, 20)}
Y = 10**10
P = 10**5
S = 10**12


def primes_up_to(end):
    return [p for p in range(3, end+1, 2)
            if all(p % i for i in range(3, isqrt(p)+1, 2))]


trial = primes_up_to(P)
labels = [p for p in trial if p > 19]
filter500 = [p for p in trial if p <= 500]
filter5000 = [p for p in trial if p <= 5000]


def ceil(x):
    return -((-S*x) // 1)


def smooth():
    # Each row stores D, tau(D), and W(2D)/(2D).
    rows = [(1, 1, F(1, 2))]
    for p, r in rates.items():
        for d, t, w in rows.copy():
            power = p
            e = 1
            while power*d <= Y:
                rate = F(1) if power == 2 else r
                rows.append((d * power, t * (e+1), w / (power*rate)))
                power *= p
                e += 1
    return rows


def extra(rows):
    # All admissible shifted primes beyond the finite prefix in the 19-smooth proof.
    full = (F(3, 4) + 1/(4*rates[2])) * prod(
        1 + 1/(r*(p-1)) for p, r in rates.items() if p > 2)
    remove = sum(w for d, t, w in rows if 2*d <= 10**7 or
                 any((2*d+1) % p == 0 for p in filter5000))
    return full - remove


@lru_cache(None)
def caps(t):
    bound = 64*t
    result = {}
    for k in range(5, 0, -1):
        for j, p in enumerate(labels):
            bound -= max(0, p - (t << k))
            if bound < 0:
                break
        else:
            raise ArithmeticError('need more primes')
        bound = result[k] = j
    return result[1], result[2]


@lru_cache(None)
def divisors(d):
    factors = [1]
    for p in rates:
        small = factors.copy()
        a = p
        while d % a == 0:
            factors.extend(a*b for b in small)
            a *= p
    return factors


@lru_cache(None)
def allowed(v):
    n = 2*v+1
    for p in filter500:
        if p*p > n:
            break
        if n % p == 0:
            return False
    return True


@lru_cache(None)
def count(s, d):
    return sum(allowed(s*f) for f in divisors(d))


def possible(p, d, t):
    n1, n2 = caps(t)
    if t + n1 < p:
        return False
    need = p-count(p, d)
    if need <= 0:
        return True
    if need > n1:
        return False
    if p > 107:
        return True
    gaps = []
    for q in labels:
        if q == p:
            continue
        if q > 2*t+n2:
            break
        gaps.append(max(0, q-count(q, d)-count(p*q, d)))
    else:
        raise ArithmeticError('insufficient child label range')
    return len(gaps) >= need and sum(sorted(gaps)[:need]) <= n2


def roots(rows):
    rows.sort(key=lambda row: -row[2])
    result = F(0)
    print('root D tau eligible_up n1_up n2_up weight_up')
    for p in labels:
        if p > 223:
            break
        for d, t, w in rows:
            if possible(p, d, t):
                print(p, d, t, count(p, d), *caps(t), ceil(w), flush=True)
                result += w
                break
        # If there was no candidate, this p contributes zero for D <= Y.
    print('through_223', ceil(result))
    # For p > 223 use only the inequality p <= t + b1.
    j = 0
    for d, t, w in rows:
        while j < len(labels) and labels[j] <= t + caps(t)[0]:
            if labels[j] > 223:
                result += w
            j += 1
    print('through_P', ceil(result))
    return result


def main():
    rows = smooth()
    small = F(11893284753001, 12*S)  # from ../bellman, 19-smooth finite prefix
    rest = extra(rows)
    print('D_count', len(rows), 'base_up', ceil(small), 'smooth_tail_up', ceil(rest))
    finite = roots(rows)
    big_d = prod(1/r for r in rates.values()) * len(labels) / (2*Y)
    moment = F(1, 2) * prod(
        max([F(1)] + [F((e+1)**3, p**e)/r for e in range(1, 4)])
        for p, r in rates.items())
    big_p = moment*27/(2*P**2)
    one = finite + big_d + big_p
    total = small + rest + 4*one
    print('large_D_up', ceil(big_d), 'large_p_up', ceil(big_p))
    print('trees_one_each_up', ceil(one), 'trees_four_each_up', ceil(4*one))
    print('total_up', ceil(total))
    if not (0 < rest and 0 < one and total < 1):
        raise ArithmeticError('insufficient bound')
    print('PASS restricted trees')


if __name__ == '__main__':
    main()
